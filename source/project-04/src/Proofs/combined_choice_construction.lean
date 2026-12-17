module

public import Proofs.box_combinatorics
public import Proofs.permutation_collision

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace combined_choice_construction
variable [Val] {J J' coproduct_type P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def equiv_fin_index_combined_choice_construction (j : J') : ℕ := Fintype.equivFin J' j

lemma equiv_fin_index_bounded (j : J') : equiv_fin_index_combined_choice_construction j < card J' := (Fintype.equivFin J' j).2
lemma equiv_fin_index_injective {i j : J'} (h : equiv_fin_index_combined_choice_construction i = equiv_fin_index_combined_choice_construction j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma equiv_fin_index_surjective {n : ℕ} (h : n < card J') : ∃ j : J', equiv_fin_index_combined_choice_construction j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [equiv_fin_index_combined_choice_construction]⟩

def combined_choice_fn_on_J (cd : ℕ → coproduct_type → F) (S : J → Prop) (j : J) : Bool ⊕ coproduct_type → F :=
  Sum.elim (fun b => cond b (ite_one_zero (S j)) 0) (cd (rank_in_subset S j))
def combined_choice_fn_on_Jprime (cd : ℕ → coproduct_type → F) (S : J → Prop) (j : J') : Bool ⊕ coproduct_type → F :=
  Sum.elim (fun b => cond b (ite_one_zero (equiv_fin_index_combined_choice_construction j < count_ones S)) 1) (cd (equiv_fin_index_combined_choice_construction j))
def choice_fn_consistency (cd : ℕ → coproduct_type → F) (c : J → Bool ⊕ coproduct_type → F) (c' : J' → Bool ⊕ coproduct_type → F) : Prop :=
  c = combined_choice_fn_on_J cd (fun j => c j (.inl true) = 1) ∧ c' = combined_choice_fn_on_Jprime cd fun j => c j (.inl true) = 1
def polynomial_growth_bounds_4 (c : J → Bool ⊕ coproduct_type → F) (c' : J' → Bool ⊕ coproduct_type → F) (v : J → Y) (v' : J' → Y) : Prop :=
  pair_collision_property (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → coproduct_type → F} {S : J → Prop}

lemma choice_fn_uniqueness (c : J → Bool ⊕ coproduct_type → F) (c' : J' → Bool ⊕ coproduct_type → F) :
    choice_fn_consistency cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = combined_choice_fn_on_J cd S ∧ c' = combined_choice_fn_on_Jprime cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [choice_fn_consistency, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, combined_choice_fn_on_J cd S j (.inl true) = 1 ↔ S j := fun j => bool_to_field_eq_one_iff_circuit_complexity_encoding_3
    exact ⟨by rw [choice_fn_consistency, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma solution_equivalence_under_injectivity (hS : count_ones S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : polynomial_growth_bounds_4 (combined_choice_fn_on_J cd S) (combined_choice_fn_on_Jprime cd S) v v' ↔ ∀ j j', S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → v j = v' j' := by
  have lt : ∀ j, S j → rank_in_subset S j < card J' := fun j h => (rank_lt_card h).trans_le hS
  simp only [polynomial_growth_bounds_4, pair_collision_property, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, combined_choice_fn_on_J, combined_choice_fn_on_Jprime, cond, bool_to_field_eq_one_iff_circuit_complexity_encoding_3]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ rank_lt_card a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := equiv_fin_index_surjective (lt j a)
      refine .inr ⟨j', e ▸ rank_lt_card a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (rank_injective_circuit_complexity_encoding b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (equiv_fin_index_injective ((hcd _ (lt j a) _ (equiv_fin_index_bounded i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := rank_surjective a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (rank_injective_circuit_complexity_encoding b' b ((hcd _ (equiv_fin_index_bounded j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (equiv_fin_index_injective (hcd _ (equiv_fin_index_bounded j') _ (equiv_fin_index_bounded i) t).symm))

lemma product_sum_identity [Fintype Y] [Zero Y] (hS : count_ones S ≤ card J') (p : J → Y) (V : Y → main_structure_valuation_derivation_bounds_2) :
    ∑ y : J' → Y, ite_one_zero (∀ j j', S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → p j = y j') *
      ∏ j', (if equiv_fin_index_combined_choice_construction j' < count_ones S then V (y j') else ite_one_zero (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, ite_one_zero (∀ j, S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → p j = v) *
      (if equiv_fin_index_combined_choice_construction j' < count_ones S then V v else ite_one_zero (v = 0)) =
      (find_first_satisfying S (equiv_fin_index_combined_choice_construction j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : find_first_satisfying S (equiv_fin_index_combined_choice_construction j') with _ | j
    · have h := pred_index_eq_none_iff.1 e
      have : ∀ v, ∀ j, S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → p j = v := fun v j a b => absurd (rank_lt_card a) (b ▸ h.not_gt)
      simpa [indicator_of_true (this _), h.not_gt] using sum_ite_eq_right (K := main_structure_valuation_derivation_bounds_2) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := pred_index_eq_some_iff.1 e
      have : ∀ v, (∀ i, S i → rank_in_subset S i = equiv_fin_index_combined_choice_construction j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [rank_injective_circuit_complexity_encoding a' a (b'.trans b.symm)]⟩
      have l : equiv_fin_index_combined_choice_construction j' < count_ones S := b ▸ rank_lt_card a
      simp [this, l, a]
  rw [← prod_option_elim_eq_prod (fun j' : J' => find_first_satisfying S (equiv_fin_index_combined_choice_construction j')) _ fun j h => ?_]
  · simp only [← one, ← sum_prod_distrib_finite]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, prod_ite_eq_ite_all, prop_to_field_indicator_iff forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := equiv_fin_index_surjective ((rank_lt_card a).trans_le hS)
    exact ⟨j', pred_index_eq_some_iff.2 ⟨a, e.symm⟩, fun i q => equiv_fin_index_injective ((pred_index_eq_some_iff.1 q).2.symm.trans e.symm)⟩

def indicator_one_or_sum_elim (auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → main_structure_valuation_derivation_bounds_2) (a : F) (p : P → F) (w : W₀ → F) : main_structure_valuation_derivation_bounds_2 :=
  if a = 1 then ite_one_zero (w = 0) else auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim p w)
def indicator_one_else_zero_pair (auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → main_structure_valuation_derivation_bounds_2) (a : F) (p : P → F) (w : W₀ → F) : main_structure_valuation_derivation_bounds_2 :=
  if a = 1 then auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim p w) else ite_one_zero (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype coproduct_type]

lemma sum_indicator_one_eq (auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → main_structure_valuation_derivation_bounds_2) {E : (W₀ → F) → main_structure_valuation_derivation_bounds_2} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, indicator_one_or_sum_elim auxiliary_structure_analytic_functions_and_graded_rings (ite_one_zero s) p w * E w = if s then 1 else ∑ w, auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [indicator_one_or_sum_elim, a, h]
lemma sum_indicator_else_eq (auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → main_structure_valuation_derivation_bounds_2) {E : (W₀ → F) → main_structure_valuation_derivation_bounds_2} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, indicator_one_else_zero_pair auxiliary_structure_analytic_functions_and_graded_rings (ite_one_zero s) p w * E w = if s then ∑ w, auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim p w) * E w else ite_one_zero (p = 0) := by
  by_cases a : s
  · simp [indicator_one_else_zero_pair, a]
  · by_cases b : p = 0 <;> simp [indicator_one_else_zero_pair, a, b, h]

def multivariate_eval (cd : ℕ → coproduct_type → F) (R₀ : (P ⊕ W₀ → F) → main_structure_valuation_derivation_bounds_2) (R₁ : (P ⊕ W₁ → F) → main_structure_valuation_derivation_bounds_2) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ coproduct_type → F) (c' : J' → Bool ⊕ coproduct_type → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero (choice_fn_consistency cd c c') * ((∏ j, ite_one_zero (c j (.inl true) = 1 ↔ S j) * indicator_one_or_sum_elim R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', indicator_one_else_zero_pair R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem main_sum_product_identity (hS : count_ones S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → main_structure_valuation_derivation_bounds_2) (R₁ : (P ⊕ W₁ → F) → main_structure_valuation_derivation_bounds_2) {E₀ : (W₀ → F) → main_structure_valuation_derivation_bounds_2} {E₁ : (W₁ → F) → main_structure_valuation_derivation_bounds_2} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {case_split_fn : (P → F) → Y} (hp : case_split_fn.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ coproduct_type → F, ∑ y, ∑ w, ∑ w', multivariate_eval cd R₀ R₁ S p c c' y w w' *
      (ite_one_zero (polynomial_growth_bounds_4 c c' (fun j => case_split_fn (p j)) fun j => case_split_fn (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ coproduct_type → F) y w w', multivariate_eval cd R₀ R₁ S p c c' y w w' *
      (ite_one_zero (polynomial_growth_bounds_4 c c' (fun j => case_split_fn (p j)) fun j => case_split_fn (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ite_one_zero (c = combined_choice_fn_on_J cd S) * (ite_one_zero (c' = combined_choice_fn_on_Jprime cd S) * (ite_one_zero (polynomial_growth_bounds_4 c c' (fun j => case_split_fn (p j)) fun j => case_split_fn (y j)) *
        ((∏ j, indicator_one_or_sum_elim R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, indicator_one_else_zero_pair R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (ite_one_zero (c = _)), prop_to_field_indicator_mul, ← prop_to_field_indicator_iff (choice_fn_uniqueness c c'), ← prop_to_field_indicator_mul]
    simp only [multivariate_eval, prod_mul_distrib, prod_ite_eq_ite_all]
    ring
  simp only [split, ← mul_sum, ← sum_mul, sum_ite_eq_right]
  rw [sum_prod_distrib_finite fun j w => indicator_one_or_sum_elim R₀ (combined_choice_fn_on_J cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => sum_prod_distrib_finite fun j w => indicator_one_else_zero_pair R₁ (combined_choice_fn_on_Jprime cd S j (.inl true)) (y j) w * E₁ w]
  simp only [solution_equivalence_under_injectivity hS hcd, hp.eq_iff, combined_choice_fn_on_J, combined_choice_fn_on_Jprime, Sum.elim_inl, cond, sum_indicator_one_eq _ h₀, sum_indicator_else_eq _ h₁,
    mul_left_comm (ite_one_zero _), ← mul_sum]
  rw [product_sum_identity hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end combined_choice_construction
end
end entropy_decomposition_determinant.circuit_complexity_encoding
