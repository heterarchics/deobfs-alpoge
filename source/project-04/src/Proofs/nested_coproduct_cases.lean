module

public import Proofs.measure_fiber_weight_bound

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
open bounded_approximation_arrays

section vars
variable (Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct : Type)
abbrev bounded_pole_structure := Q × R ⊕ Q × (Bool ⊕ coproduct_type) ⊕ B × (Bool ⊕ coproduct_type) ⊕ B × (R ⊕ X) ⊕ Q × torsion_character_quotient_representation × index_type_third_coproduct ⊕ B × six_condition_conjunction_structure × index_type_third_coproduct
abbrev tree_node_tree_pullback_submodule := Q × X ⊕ bounded_pole_structure Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct
variable {Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct}
def pair_zmod_lift (q : Q) : R ⊕ X → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def case_q_with_bool_or_opaque (q : Q) (t : Bool ⊕ coproduct_type) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inl (q, t)))
def case_b_with_bool_or_opaque (b : B) (t : Bool ⊕ coproduct_type) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inr (.inl (b, t))))
def case_b_with_r_or_x (b : B) (i : R ⊕ X) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inr (.inr (.inl (b, i)))))
def case_q_with_opaque_pair (q : Q) (i : torsion_character_quotient_representation × index_type_third_coproduct) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def case_b_with_opaque_pair (b : B) (i : six_condition_conjunction_structure × index_type_third_coproduct) : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def reindex_multiset_element {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : bool_vec T → ι → F) (j : bool_vec T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct N : Type} {T : ℕ}

def case_split_fn (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma extend_sum_map_injective [Val] (e : R ↪ N) : (case_split_fn (X := X) e).Injective := fun p p' h => by
  have h1 := (extend_injective_iff_circuit_complexity_encoding_2 e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma extend_sum_map_surjective_onto [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    depends_on_single_coord fun z : ι → F => case_split_fn e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact extend_preserves_finite_rank e (fun r => v (.inl r)) n
  | inr i => exact depends_on_single_coord.block_to_move _

def preimage_2 (e : R ↪ N) (z : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) :
    (Q ⊕ B) × ((Bool ⊕ coproduct_type) ⊕ N ⊕ X) ⊕ (Q × torsion_character_quotient_representation ⊕ B × six_condition_conjunction_structure) × index_type_third_coproduct → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (case_q_with_bool_or_opaque q t)) (case_split_fn e fun i => z (pair_zmod_lift q i)) p.2)
      fun b => Sum.elim (fun t => z (case_b_with_bool_or_opaque b t)) (case_split_fn e fun i => z (case_b_with_r_or_x b i)) p.2)
    fun p => p.1.elim (fun q => z (case_q_with_opaque_pair q.1 (q.2, p.2))) fun b => z (case_b_with_opaque_pair b.1 (b.2, p.2))
lemma combine_cases_map_surjective [Val] (e : R ↪ N) (k) : depends_on_single_coord fun z : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F => preimage_2 e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact depends_on_single_coord.block_to_move _
  · exact haveI : Nonempty (tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) := ⟨case_q_with_bool_or_opaque q (.inl true)⟩; extend_sum_map_surjective_onto e (pair_zmod_lift q) n
  · exact depends_on_single_coord.block_to_move _
  · exact haveI : Nonempty (tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) := ⟨case_b_with_bool_or_opaque b (.inl true)⟩; extend_sum_map_surjective_onto e (case_b_with_r_or_x b) n
  · exact depends_on_single_coord.block_to_move _
  · exact depends_on_single_coord.block_to_move _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype coproduct_type] [Fintype torsion_character_quotient_representation] [Fintype six_condition_conjunction_structure] [Fintype index_type_third_coproduct]

def union_of_intervals {torsion_character_quotient_representation : Type} [Fintype torsion_character_quotient_representation] (E : (index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2) (w : torsion_character_quotient_representation × index_type_third_coproduct → F) : main_structure_valuation_derivation_bounds_2 := ∏ j, E fun i => w (j, i)

lemma both_decomposition_identity (e : R ↪ N) (E : (index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2) (z : bool_vec T → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) :
    both product_no_Q_index (product_of_evaluations_circuit_complexity_encoding E) (fun g => preimage_2 e (z g)) =
      ite_one_zero (polynomial_growth_bounds_4 (reindex_multiset_element case_q_with_bool_or_opaque z) (reindex_multiset_element case_b_with_bool_or_opaque z) (fun j => case_split_fn e (reindex_multiset_element pair_zmod_lift z j)) fun j => case_split_fn e (reindex_multiset_element case_b_with_r_or_x z j)) *
        ((∏ j, union_of_intervals E (reindex_multiset_element case_q_with_opaque_pair z j)) * ∏ j, union_of_intervals E (reindex_multiset_element case_b_with_opaque_pair z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (bool_vec T) Q B).symm
    rw [product_no_Q_index, indicator_eq_sum, indexed_family_decomposition_iff (I := fun _ : Unit => bool_vec T × Q ⊕ bool_vec T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, polynomial_growth_bounds_4]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [product_of_evaluations_circuit_complexity_encoding, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def int_valuation (cd : ℕ → coproduct_type → F) (approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ torsion_character_quotient_representation × index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2)
    (R₁ : ((R ⊕ X) ⊕ six_condition_conjunction_structure × index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2) (z : bool_vec T → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero (∀ j, ∑ q, encard_cover_bound approximation_step_frobenius_approximation_convergence (fun r => reindex_multiset_element pair_zmod_lift z q (.inl r)) j ≤ σ) *
    multivariate_eval cd R₀ R₁ (fun q => ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence fun r => reindex_multiset_element pair_zmod_lift z q (.inl r)) (reindex_multiset_element pair_zmod_lift z) (reindex_multiset_element case_q_with_bool_or_opaque z) (reindex_multiset_element case_b_with_bool_or_opaque z) (reindex_multiset_element case_b_with_r_or_x z)
      (reindex_multiset_element case_q_with_opaque_pair z) (reindex_multiset_element case_b_with_opaque_pair z)

variable {cd : ℕ → coproduct_type → F} {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ torsion_character_quotient_representation × index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2}
  {R₁ : ((R ⊕ X) ⊕ six_condition_conjunction_structure × index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2}

lemma bounded_weighted_sum_nonneg (h₀ : ∀ x, is_sign_type_value (R₀ x)) (h₁ : ∀ x, is_sign_type_value (R₁ x)) (z : bool_vec T → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) :
    is_sign_type_value (int_valuation cd approximation_step_frobenius_approximation_convergence σ σ₁ R₀ R₁ z) :=
  (is_sign_type_value.ite_one_zero _).mul ((is_sign_type_value.ite_one_zero _).mul ((is_sign_type_value.finset_prod_x fun _ => (is_sign_type_value.ite_one_zero _).mul ((is_sign_type_value.ite_one_zero _).pred_ite (h₀ _))).mul
    (is_sign_type_value.finset_prod_x fun _ => (h₁ _).pred_ite (is_sign_type_value.ite_one_zero _))))

lemma sum_decomposition_fintype {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → main_structure_valuation_derivation_bounds_2) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_elim_decomposition_circuit_complexity_encoding, sum_curry_pair]

theorem main_counting_identity_combined_choice_construction_2 (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (bool_vec T × B))
    (hcd : ∀ a < card (bool_vec T × B), ∀ b < card (bool_vec T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2} (hE : E 0 = 1) {V : (R → F) → (X → F) → main_structure_valuation_derivation_bounds_2}
    (h₀ : ∀ κ, good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * union_of_intervals E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * union_of_intervals E w) (x : bool_vec T → Q × X → F) :
    ∑ u : bool_vec T → bounded_pole_structure Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F, int_valuation cd approximation_step_frobenius_approximation_convergence σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both product_no_Q_index (product_of_evaluations_circuit_complexity_encoding E) (fun g => preimage_2 e (Sum.elim (x g) (u g))) =
      ∑ κ : bool_vec T × Q → R → F, ite_one_zero (∀ j, ∑ q, encard_cover_bound approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have kronecker_delta_index : ∀ (torsion_character_quotient_representation : Type) [Fintype torsion_character_quotient_representation], union_of_intervals E (0 : torsion_character_quotient_representation × index_type_third_coproduct → F) = 1 := fun torsion_character_quotient_representation _ => prod_eq_one fun _ _ => hE
  simp only [both_decomposition_identity, sum_decomposition_fintype, sum_curry_pair (X := bool_vec T) (S := B) (Λ := six_condition_conjunction_structure × index_type_third_coproduct)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : bool_vec T → _ → F, reindex_multiset_element pair_zmod_lift (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      bool_vec T → tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [int_valuation, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, encard_cover_bound approximation_step_frobenius_approximation_convergence (κ q) j ≤ σ
  swap
  · simp only [indicator_of_false hκ, zero_mul]
  congr 1
  refine (main_sum_product_identity (counting_non_satisfying_bound hl hσ hκ) hcd R₀ R₁ (kronecker_delta_index torsion_character_quotient_representation) (kronecker_delta_index six_condition_conjunction_structure) (extend_sum_map_injective e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem complexity_bound_from_main_identity {w x s₀ s₁ : ℕ} (hl : ∀ r j, approximation_step_frobenius_approximation_convergence r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : coproduct_type ≃ Fin w)
    (h₀ : expressible_by_small_circuit_val s₀ R₀) (h₁ : expressible_by_small_circuit_val s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    expressible_by_small_shifted_circuit_single (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (torsion_character_quotient_representation × index_type_third_coproduct) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (six_condition_conjunction_structure × index_type_third_coproduct)))))) (x * T ^ 2)
      (int_valuation (T := T) (Q := Q) (B := B) (sign_to_pair e) approximation_step_frobenius_approximation_convergence σ σ₁ R₀ R₁) := by
  have hw' : card coproduct_type = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have tuple_x : ∀ (I : Type) [Fintype I], card (bool_vec T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : expressible_by_small_circuit_val (x * 2 ^ T) fun y : bool_vec T × ((Q ⊕ B) × (Bool ⊕ coproduct_type)) → F =>
      ite_one_zero (choice_fn_consistency (sign_to_pair e) (fun (j : bool_vec T × Q) t => y (j.1, .inl j.2, t))
        fun (j : bool_vec T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.valuation_trivial
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun y => indicator_of_true ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine degree_monotone_circuit_complexity_encoding (encoding_pair_comparison e ?_ ?_ (fun _ _ => depends_on_single_coord.block_to_move _) fun _ _ => depends_on_single_coord.block_to_move _) ?_
    · rw [tuple_x, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [tuple_x, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [tuple_x, tuple_x, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (uniformly_expressible_family.delta_family (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).multi_poly_index_map (κ := tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) fun p => p.1.elim case_q_with_bool_or_opaque case_b_with_bool_or_opaque p.2
  have c2 : expressible_by_small_circuit (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (torsion_character_quotient_representation × index_type_third_coproduct) + 10 * s₀)))
      fun z : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F => ∏ q, ite_one_zero (z (case_q_with_bool_or_opaque q (.inl true)) = 1 ↔
        ¬ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence fun r => z (pair_zmod_lift q (.inl r))) *
        indicator_one_or_sum_elim R₀ (z (case_q_with_bool_or_opaque q (.inl true))) (fun i => z (pair_zmod_lift q i)) fun i => z (case_q_with_opaque_pair q i) := measurable_finprod fun q => by
    have : Nonempty (tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) := ⟨case_q_with_bool_or_opaque q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (encoding_negated_weight_condition hl (by rw [pow_succ]; omega) (fun _ => depends_on_single_coord.block_to_move _) (depends_on_single_coord.block_to_move _)).mul
      (encoding_triple_predicate h₀ (depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _)
  have matrix_divisibility_implies_subspace_preservation : expressible_by_small_circuit (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (six_condition_conjunction_structure × index_type_third_coproduct))))
      fun z : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F => ∏ b,
        indicator_one_else_zero_pair R₁ (z (case_b_with_bool_or_opaque b (.inl true))) (fun i => z (case_b_with_r_or_x b i)) fun i => z (case_b_with_opaque_pair b i) := measurable_finprod fun b => by
    have : Nonempty (tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct) := ⟨case_b_with_bool_or_opaque b (.inl true)⟩
    exact scaled_sum_expressible_by_small_circuit h₁ (depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.block_to_move _) fun _ => depends_on_single_coord.block_to_move _
  refine ((uniformly_expressible_family.of_fintype_sum (encoding_universal_sum_bound (σ := σ) hl hR (κ := fun (z : tree_node_tree_pullback_submodule Q B R X coproduct_type torsion_character_quotient_representation six_condition_conjunction_structure index_type_third_coproduct → F) q r => z (pair_zmod_lift q (.inl r)))
    fun _ _ => depends_on_single_coord.block_to_move _)).mul (c1.mul (uniformly_expressible_family.implies_loc (c2.mul matrix_divisibility_implies_subspace_preservation)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [int_valuation, multivariate_eval, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (bool_vec T)))]
  rfl

end combined_choice_construction

open bounded_approximation_arrays combined_choice_construction in
theorem main_complexity_theorem_circuit_complexity_encoding_2 [Val] {P : approx_params} {k σ₁ nR T weight_bracket_coefficients x : ℕ} {perturbation_weight sz : Bool → ℕ} {X index_type_third_coproduct Q R : Type} [Fintype X] [Fintype index_type_third_coproduct]
    [Fintype Q] [Fintype R] {E : (index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2} {f : (X → F) → main_structure_valuation_derivation_bounds_2} {approximation_step_frobenius_approximation_convergence : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → main_structure_valuation_derivation_bounds_2} (hV : main_data_structure_main_implication_chain_2 P k f approximation_step_frobenius_approximation_convergence V) (hR : card R ≤ nR)
    (h : ∀ sigma_tendsto_at_top, ∃ auxiliary_structure_analytic_functions_and_graded_rings : ((R ⊕ X) ⊕ Fin (perturbation_weight sigma_tendsto_at_top) × index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2, expressible_by_small_circuit_val (sz sigma_tendsto_at_top) auxiliary_structure_analytic_functions_and_graded_rings ∧ (∀ x, is_sign_type_value (auxiliary_structure_analytic_functions_and_graded_rings x)) ∧
      ∀ κ, sigma_tendsto_at_top = true ∨ good_function_structure_probabilistic_independence_bounds σ₁ approximation_step_frobenius_approximation_convergence κ → ∀ x,
        V κ x = ∑ w, auxiliary_structure_analytic_functions_and_graded_rings (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (weight_bracket_coefficients * 2 ^ T))
    (h3 : (card Q + weight_bracket_coefficients + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    extended_structure_with_deg_bound P.dual_pair_separation P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + perturbation_weight false * card index_type_third_coproduct + nR + (k + 1) * T) +
                                      weight_bracket_coefficients * (sz true + perturbation_weight true * card index_type_third_coproduct + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
                                      card Q * (nR + perturbation_weight false * card index_type_third_coproduct + 3 * T) + weight_bracket_coefficients * (nR + card X + perturbation_weight true * card index_type_third_coproduct + 3 * T)⟩
      (product_of_evaluations_circuit_complexity_encoding (T := T) (J := Q) f) (both (product_no_Q_index (J := Q ⊕ Fin weight_bracket_coefficients) (coproduct_type := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (product_of_evaluations_circuit_complexity_encoding (J := Q × Fin (perturbation_weight false) ⊕ Fin weight_bracket_coefficients × Fin (perturbation_weight true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left weight_bracket_coefficients hR
  have tuple_x : card (bool_vec T × Fin weight_bracket_coefficients) = weight_bracket_coefficients * 2 ^ T := by simp [mul_comm]
  have hW : weight_bracket_coefficients ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨bounded_pole_structure Q (Fin weight_bracket_coefficients) R X (Fin T ⊕ Fin T) (Fin (perturbation_weight false)) (Fin (perturbation_weight true)) index_type_third_coproduct, inferInstance,
    int_valuation (sign_to_pair finSumFinEquiv) approximation_step_frobenius_approximation_convergence P.σ σ₁ R₀ R₁, preimage_2 e, ?_,
    (complexity_bound_from_main_identity hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (bounded_weighted_sum_nonneg s₀ s₁ z).bounded_z_le_R, (bounded_weighted_sum_nonneg s₀ s₁ z).poly_range_in_domain⟩, combine_cases_map_surjective e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left weight_bracket_coefficients (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      perturbation_weight false * card index_type_third_coproduct = u, perturbation_weight true * card index_type_third_coproduct = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm weight_bracket_coefficients, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := bool_vec T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : bool_vec T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => is_sign_type_value.one_2.poly_range_in_domain) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [product_of_evaluations_circuit_complexity_encoding, Fintype.prod_prod_type]
    · rw [main_counting_identity_combined_choice_construction_2 hV.1 (tuple_x ▸ h2) (encode_nat_injective _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [tuple_x, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end entropy_decomposition_determinant.circuit_complexity_encoding
