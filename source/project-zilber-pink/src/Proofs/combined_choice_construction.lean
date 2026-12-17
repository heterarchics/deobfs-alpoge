module
public import Proofs.box_circuit_complexity
public import Proofs.permutation_multilinear_decomp

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace combined_choice_construction
variable [Val] {J J' hensel_lift_structure P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def equiv_fin_index_combined_choice_construction (j : J') : ℕ := Fintype.equivFin J' j

lemma index_lt_card_combined_choice_construction (j : J') : equiv_fin_index_combined_choice_construction j < card J' := by
  exact (Fintype.equivFin J' j).2
lemma index_injective_combined_choice_construction {i j : J'} (h : equiv_fin_index_combined_choice_construction i = equiv_fin_index_combined_choice_construction j) : i = j := by
  exact (Fintype.equivFin J').injective (Fin.ext h)
lemma index_surjective {n : ℕ} (h : n < card J') : ∃ j : J', equiv_fin_index_combined_choice_construction j = n := by
  exact ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [equiv_fin_index_combined_choice_construction]⟩

def combined_choice_fn_on_J (cd : ℕ → hensel_lift_structure → F) (S : J → Prop) (j : J) : Bool ⊕ hensel_lift_structure → F :=
  Sum.elim (fun b => cond b (lift_equiv (S j)) 0) (cd (rank_in_subset S j))
def combined_choice_fn_on_Jprime (cd : ℕ → hensel_lift_structure → F) (S : J → Prop) (j : J') : Bool ⊕ hensel_lift_structure → F :=
  Sum.elim (fun b => cond b (lift_equiv (equiv_fin_index_combined_choice_construction j < small_nats_distinct_mod_p_private S)) 1) (cd (equiv_fin_index_combined_choice_construction j))
def choice_fn_consistency (cd : ℕ → hensel_lift_structure → F) (c : J → Bool ⊕ hensel_lift_structure → F) (c' : J' → Bool ⊕ hensel_lift_structure → F) : Prop :=
  c = combined_choice_fn_on_J cd (fun j => c j (.inl true) = 1) ∧ c' = combined_choice_fn_on_Jprime cd fun j => c j (.inl true) = 1
def polynomial_growth_bounds_5 (c : J → Bool ⊕ hensel_lift_structure → F) (c' : J' → Bool ⊕ hensel_lift_structure → F) (v : J → Y) (v' : J' → Y) : Prop :=
  pair_collision_property (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → hensel_lift_structure → F} {S : J → Prop}

lemma coloring_unique_iff (c : J → Bool ⊕ hensel_lift_structure → F) (c' : J' → Bool ⊕ hensel_lift_structure → F) :
    choice_fn_consistency cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = combined_choice_fn_on_J cd S ∧ c' = combined_choice_fn_on_Jprime cd S := by
  have key : ∀ c : J → Bool ⊕ hensel_lift_structure → F, (∀ j, c j (.inl true) = 1 ↔ S j) → (fun j => c j (.inl true) = 1) = S :=
    fun c h => funext fun j => propext (h j)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [key c h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, combined_choice_fn_on_J cd S j (.inl true) = 1 ↔ S j := fun j => by simp [combined_choice_fn_on_J, ite_bool_eq_one_iff]
    exact ⟨⟨by rw [key _ h3], by rw [key _ h3]⟩, h3⟩

lemma coloring_pair_equiv_pointwise (hS : small_nats_distinct_mod_p_private S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : polynomial_growth_bounds_5 (combined_choice_fn_on_J cd S) (combined_choice_fn_on_Jprime cd S) v v' ↔ ∀ j j', S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → v j = v' j' := by
  have act : ∀ q : Prop, (lift_equiv q : F) = 1 → q := fun q h => by rwa [ite_bool_eq_one_iff] at h
  have hN : ∀ j, S j → rank_in_subset S j < card J' := fun j hj => (enumeration_index_lt_card hj).trans_le hS
  constructor
  · intro H j j' hj e
    obtain ⟨i, -, ht, hr, boolean_component_weight, -⟩ := H (.inl j) (show (lift_equiv (S j) : F) = 1 from positive_eq_one hj)
    rcases i with i | i
    · exact (hr rfl).elim
    · have ht' : cd (rank_in_subset S j) = cd (equiv_fin_index_combined_choice_construction i) := ht
      obtain rfl : i = j' := index_injective_combined_choice_construction ((hcd _ (hN j hj) _ (index_lt_card_combined_choice_construction i) ht').symm.trans e)
      exact boolean_component_weight
  · intro H i hi
    rcases i with j | j'
    · have hj : S j := act (S j) hi
      obtain ⟨j', hj'⟩ := index_surjective (hN j hj)
      refine ⟨.inr j', show (lift_equiv (equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S) : F) = 1 from positive_eq_one (hj' ▸ enumeration_index_lt_card hj),
        show cd (rank_in_subset S j) = cd (equiv_fin_index_combined_choice_construction j') by rw [hj'], show (0 : F) ≠ 1 from zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (rank_in_subset S j) = cd (rank_in_subset S k) := ht
        exact .inl (congrArg _ (enumeration_index_injective hk' hj (hcd _ (hN j hj) _ (hN k hk') ht').symm))
      · have ht' : cd (rank_in_subset S j) = cd (equiv_fin_index_combined_choice_construction k) := ht
        exact .inr (congrArg _ (index_injective_combined_choice_construction ((hcd _ (hN j hj) _ (index_lt_card_combined_choice_construction k) ht').symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := index_surjective_below_card (act (equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S) hi)
      refine ⟨.inl j, show (lift_equiv (S j) : F) = 1 from positive_eq_one hj,
        show cd (equiv_fin_index_combined_choice_construction j') = cd (rank_in_subset S j) by rw [e], show (1 : F) ≠ 0 from one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (equiv_fin_index_combined_choice_construction j') = cd (rank_in_subset S k) := ht
        exact .inr (congrArg _ (enumeration_index_injective hk' hj ((hcd _ (index_lt_card_combined_choice_construction j') _ (hN k hk') ht').symm.trans e.symm)))
      · have ht' : cd (equiv_fin_index_combined_choice_construction j') = cd (equiv_fin_index_combined_choice_construction k) := ht
        exact .inl (congrArg _ (index_injective_combined_choice_construction (hcd _ (index_lt_card_combined_choice_construction j') _ (index_lt_card_combined_choice_construction k) ht').symm))

lemma sum_product_coloring_identity [Fintype Y] [Zero Y] (hS : small_nats_distinct_mod_p_private S ≤ card J') (p : J → Y) (V : Y → p_adic_condition) :
    ∑ y : J' → Y, lift_equiv (∀ j j', S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → p j = y j') *
      ∏ j', (if equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S then V (y j') else lift_equiv (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → p j = y j') ↔
      ∀ j', ∀ j, find_first_satisfying S (equiv_fin_index_combined_choice_construction j') = some j → p j = y j' := fun y => by
    simp only [pred_index_eq_some_iff]
    exact ⟨fun h j' j hj => h j j' hj.1 hj.2, fun h j j' hj e => h j' j ⟨hj, e⟩⟩
  have e1 : ∀ y : J' → Y, lift_equiv (∀ j j', S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → p j = y j') *
      ∏ j', (if equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S then V (y j') else lift_equiv (y j' = 0)) =
      ∏ j', (lift_equiv (∀ j, find_first_satisfying S (equiv_fin_index_combined_choice_construction j') = some j → p j = y j') *
        (if equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S then V (y j') else lift_equiv (y j' = 0))) := fun y => by
    rw [prop_to_field_indicator_iff (hQ y), ← indicator_prod_eq_forall (fun j' => ∀ j, find_first_satisfying S (equiv_fin_index_combined_choice_construction j') = some j → p j = y j'),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun y _ => e1 y, sum_prod_distrib_finite (X := fun _ : J' => Y) (fun j' y => lift_equiv (∀ j, find_first_satisfying S (equiv_fin_index_combined_choice_construction j') = some j → p j = y) *
    (if equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S then V y else lift_equiv (y = 0)))]
  rw [← prod_option_elim_eq_prod (fun j' : J' => find_first_satisfying S (equiv_fin_index_combined_choice_construction j')) (fun j => if S j then V (p j) else 1) ?_]
  · refine Finset.prod_congr rfl fun j' _ => ?_
    rcases hn : find_first_satisfying S (equiv_fin_index_combined_choice_construction j') with _ | j
    · have hc : ¬ equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S := not_lt.2 (pred_index_eq_none_iff.1 hn)
      simp [hc, indep_congr_x]
    · obtain ⟨hj, e⟩ := pred_index_eq_some_iff.1 hn
      have hc : equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S := e ▸ enumeration_index_lt_card hj
      have hi : ∀ y, (∀ j₀, some j = some j₀ → p j₀ = y) ↔ p j = y := fun y => by simp
      simp only [hc, ↓reduceIte, hi, indicator_delta_left, Option.elim, hj]
  · intro j hj
    have hS' : S j := by by_contra h; exact hj (by simp [h])
    obtain ⟨j', hj'⟩ := index_surjective ((enumeration_index_lt_card hS').trans_le hS)
    refine ⟨j', pred_index_eq_some_iff.2 ⟨hS', hj'.symm⟩, fun i hi => index_injective_combined_choice_construction ((pred_index_eq_some_iff.1 hi).2.symm.trans hj'.symm)⟩

def indicator_one_or_sum_elim (auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → p_adic_condition) (a : F) (p : P → F) (w : W₀ → F) : p_adic_condition :=
  if a = 1 then lift_equiv (w = 0) else auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim p w)
def indicator_one_else_zero_pair (auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → p_adic_condition) (a : F) (p : P → F) (w : W₀ → F) : p_adic_condition :=
  if a = 1 then auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim p w) else lift_equiv (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype hensel_lift_structure]

lemma sum_split_if_true (auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → p_adic_condition) {E : (W₀ → F) → p_adic_condition} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, indicator_one_or_sum_elim auxiliary_structure_analytic_functions_and_graded_rings (lift_equiv s) p w * E w = if s then 1 else ∑ w, auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim p w) * E w := by
  by_cases hs : s
  · simp [indicator_one_or_sum_elim, hs, indicator_delta_right, h]
  · simp [indicator_one_or_sum_elim, hs]
lemma sum_split_if_false (auxiliary_structure_analytic_functions_and_graded_rings : (P ⊕ W₀ → F) → p_adic_condition) {E : (W₀ → F) → p_adic_condition} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, indicator_one_else_zero_pair auxiliary_structure_analytic_functions_and_graded_rings (lift_equiv s) p w * E w = if s then ∑ w, auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim p w) * E w else lift_equiv (p = 0) := by
  by_cases hs : s
  · simp [indicator_one_else_zero_pair, hs]
  · rw [negative_eq_zero hs]
    simp only [indicator_one_else_zero_pair, hs, zero_ne_one, ↓reduceIte, ← prop_to_field_indicator_mul, mul_assoc]
    rw [← Finset.mul_sum, indicator_delta_right, h, mul_one]

def multivariate_eval (cd : ℕ → hensel_lift_structure → F) (R₀ : (P ⊕ W₀ → F) → p_adic_condition) (R₁ : (P ⊕ W₁ → F) → p_adic_condition) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ hensel_lift_structure → F) (c' : J' → Bool ⊕ hensel_lift_structure → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : p_adic_condition :=
  lift_equiv (choice_fn_consistency cd c c') * ((∏ j, lift_equiv (c j (.inl true) = 1 ↔ S j) * indicator_one_or_sum_elim R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', indicator_one_else_zero_pair R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem multilinear_sum_product_identity (hS : small_nats_distinct_mod_p_private S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → p_adic_condition) (R₁ : (P ⊕ W₁ → F) → p_adic_condition) {E₀ : (W₀ → F) → p_adic_condition} {E₁ : (W₁ → F) → p_adic_condition} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {case_split_fn : (P → F) → Y} (hp : case_split_fn.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ hensel_lift_structure → F, ∑ y, ∑ w, ∑ w', multivariate_eval cd R₀ R₁ S p c c' y w w' *
      (lift_equiv (polynomial_growth_bounds_5 c c' (fun j => case_split_fn (p j)) fun j => case_split_fn (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  classical
  have h_flat_inequality : ∀ (c : J → Bool ⊕ hensel_lift_structure → F) (c' : J' → Bool ⊕ hensel_lift_structure → F) (y : J' → P → F) (w : J → W₀ → F)
      (w' : J' → W₁ → F), multivariate_eval cd R₀ R₁ S p c c' y w w' = lift_equiv (c = combined_choice_fn_on_J cd S) * lift_equiv (c' = combined_choice_fn_on_Jprime cd S) *
      ((∏ j, indicator_one_or_sum_elim R₀ (c j (.inl true)) (p j) (w j)) * ∏ j', indicator_one_else_zero_pair R₁ (c' j' (.inl true)) (y j') (w' j')) := by
    intro c c' y w w'
    have key : lift_equiv (choice_fn_consistency cd c c') * lift_equiv (∀ j, c j (.inl true) = 1 ↔ S j) = (lift_equiv (c = combined_choice_fn_on_J cd S) * lift_equiv (c' = combined_choice_fn_on_Jprime cd S) : p_adic_condition) := by
      rw [prop_to_field_indicator_mul, prop_to_field_indicator_iff (coloring_unique_iff c c'), ← prop_to_field_indicator_mul]
    rw [multivariate_eval, Finset.prod_mul_distrib, indicator_prod_eq_forall, ← key]
    ring
  rw [Finset.sum_eq_single (combined_choice_fn_on_J cd S) (fun c _ hc => by simp [h_flat_inequality, hc]) (by simp),
    Finset.sum_eq_single (combined_choice_fn_on_Jprime cd S) (fun c _ hc => by simp [h_flat_inequality, hc]) (by simp)]
  simp only [h_flat_inequality, prop_to_field_indicator_iff (coloring_pair_equiv_pointwise hS hcd _ _), hp.eq_iff, prop_to_field_indicator_true, one_mul]
  simp only [combined_choice_fn_on_J, combined_choice_fn_on_Jprime, Sum.elim_inl, Bool.cond_true]
  calc _ = ∑ y : J' → P → F, lift_equiv (∀ j j', S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → p j = y j') *
          ((∏ j, ∑ x, indicator_one_or_sum_elim R₀ (lift_equiv (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, indicator_one_else_zero_pair R₁ (lift_equiv (equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S)) (y j') x * E₁ x) := Finset.sum_congr rfl fun y _ => by
        rw [← sum_prod_distrib_finite (X := fun _ : J => W₀ → F) (fun j x => indicator_one_or_sum_elim R₀ (lift_equiv (S j)) (p j) x * E₀ x),
          ← sum_prod_distrib_finite (X := fun _ : J' => W₁ → F) (fun j' x => indicator_one_else_zero_pair R₁ (lift_equiv (equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S)) (y j') x * E₁ x),
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [Finset.prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, lift_equiv (∀ j j', S j → rank_in_subset S j = equiv_fin_index_combined_choice_construction j' → p j = y j') *
          ∏ j', (if equiv_fin_index_combined_choice_construction j' < small_nats_distinct_mod_p_private S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else lift_equiv (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [sum_split_if_true R₀ h₀, sum_split_if_false R₁ h₁]
      ring
    _ = _ := by
      have hs := sum_product_coloring_identity (J' := J') hS p (fun x => ∑ w, R₁ (Sum.elim x w) * E₁ w)
      rw [hs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp

end combined_choice_construction
end
end entropy_decomposition_determinant.circuit_complexity_encoding
