module

public import Proofs.permutation_coding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace permutation_coding_structure
variable (C : permutation_coding_structure π)
def swap_pair (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev homogeneous_eval_membership_relation := {p : J × Bool // ¬ C.first_coord_increases p.2 p.1}
lemma swap_eq_iff_sigma_eq (p : J × Bool) : C.swap_pair p = p ↔ C.σ p.2 p.1 = p.1 := by simp [swap_pair, Prod.ext_iff]
lemma swap_involutive_involution_swap_representatives (p : J × Bool) : C.swap_pair (C.swap_pair p) = p := by simp [swap_pair, C.inv]
lemma swap_properties (p : J × Bool) : C.swap_pair (C.swap_pair p) = p ∧ (C.swap_pair p = p → ¬ C.first_coord_increases p.2 p.1) ∧
    (C.swap_pair p ≠ p → (¬ C.first_coord_increases (C.swap_pair p).2 (C.swap_pair p).1 ↔ ¬ ¬ C.first_coord_increases p.2 p.1)) :=
  ⟨C.swap_involutive_involution_swap_representatives p, fun h t => C.increases_implies_not_fixed t ((C.swap_eq_iff_sigma_eq p).1 h), fun h => not_congr (C.increases_toggles_under_sigma (mt (C.swap_eq_iff_sigma_eq p).2 h))⟩
def rep (p : J × Bool) : C.homogeneous_eval_membership_relation :=
  if h : C.first_coord_increases p.2 p.1 then ⟨C.swap_pair p, fun t => (C.increases_toggles_under_sigma (C.increases_implies_not_fixed h)).1 t h⟩ else ⟨p, h⟩
lemma rep_section (r : C.homogeneous_eval_membership_relation) : C.rep r.1 = r := dif_neg r.2
lemma rep_swap_invariant (p : J × Bool) : C.rep (C.swap_pair p) = C.rep p := by
  have := C.swap_properties p
  unfold rep
  split_ifs <;> simp only [Subtype.mk.injEq] <;> grind
lemma rep_is_p_or_swap_p (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.swap_pair p := by
  unfold rep; split_ifs <;> simp

lemma sum_over_invariant_functions_involution_swap_representatives {V : Type} [Fintype V] (G : (J × Bool → V) → main_structure_valuation_derivation_bounds_2) :
    ∑ m : J × Bool → V, ite_one_zero (∀ p, m p = m (C.swap_pair p)) * G m = ∑ μ : C.homogeneous_eval_membership_relation → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun (μ : C.homogeneous_eval_membership_relation → V) p => μ (C.rep p)) (fun μ μ' e => funext fun r => ?_) _ _
    (fun m n => ?_) fun μ => ?_).symm
  · simpa [C.rep_section] using congrFun e r
  · refine mul_eq_zero_of_left (indicator_of_false fun e => n ⟨fun r => m r, funext fun p => ?_⟩) _
    rcases C.rep_is_p_or_swap_p p with t | t <;> simp only [t, ← e]
  · rw [indicator_of_true fun p => by simp only [C.rep_swap_invariant], one_mul]
end permutation_coding_structure

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (indexed_product_type R w ⊕ Bool × L → F) → main_structure_valuation_derivation_bounds_2) (c : J → Option (Bool × Fin τ) → F)

def multivariate_eval (x : J × Bool × L → F) (y : (J × subexponential_growth R) × nested_bool_fin_sum_type R τ w → F) : main_structure_valuation_derivation_bounds_2 :=
  ∏ j, state_type_bounded_approximation_arrays e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def additivity_defect (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def permutation_coding_structure.lift_to_pair_construction (C : permutation_coding_structure π) (m : J × Bool → indexed_product_type R w → F) : (J × subexponential_growth R) × nested_bool_fin_sum_type R τ w → F :=
  curry_at_pair e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def permutation_coding_structure.frame_point_map (C : permutation_coding_structure π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : indexed_product_type R w → F) : main_structure_valuation_derivation_bounds_2 :=
  if C.swap_pair r = r then ite_one_zero (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.swap_pair r) r)))

def support_condition_masking_complexity_framework : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma vanishing_under_support (h2 : support_condition_masking_complexity_framework A) {g g' m x} (h : constraint_poly_masking_complexity_framework A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  rw [constraint_poly_masking_complexity_framework, ← Sum.elim_comp_inl_inr m] at h
  have t : m (.inl j) = 0 := (field_element_is_zero_or_one _).resolve_right t
  split_ifs at h
  exacts [h2 _ _ _ _ h j i t, h2 _ _ _ _ h j i t, congrFun (prop_to_field_indicator_nonzero_implies_true h).1 (.inr (j, i))]

lemma equiv_pointwise_condition_iff_global (hk : card J ≤ 2 ^ k) (h : valid_encoding_structure_masking_complexity_framework c π) (C : permutation_coding_structure π) (y : (J × subexponential_growth R) × nested_bool_fin_sum_type R τ w → F)
    (m : J → Bool × indexed_product_type R w → F) : (∀ j, solution_condition_masking_complexity_framework e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = curry_at_pair e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun n => funext fun p => (n p.1.1).1 (p.1.2, p.2), fun e j => ⟨fun p => congrFun e _, ?_, fun t p => ?_⟩⟩
  · simpa [funext (C.u_extract_coord hk _ _)] using (C.approximation_step_frobenius_approximation_convergence C.a).2 rfl (π⁻¹ j)
  · simp [permutation_coding_structure.u, (Equiv.symm_apply_eq π).2 (h.idle j t).symm]

theorem def_reindex_slice (hk : card J ≤ 2 ^ k) (h2 : support_condition_masking_complexity_framework A) (h : valid_encoding_structure_masking_complexity_framework c π) (C : permutation_coding_structure π) (x y) :
    multivariate_eval e₁ e₂ e₃ A c x y * valuation_adic_condition y = ∑ v, ∑ m : J × Bool → indexed_product_type R w → F, ite_one_zero (∀ p, m p = m (C.swap_pair p)) *
      (ite_one_zero (y = C.lift_to_pair_construction e₁ e₂ e₃ c m) *
        ∏ p, constraint_poly_masking_complexity_framework A (ite_one_zero (C.first_coord_increases p.2 p.1)) (ite_one_zero (C.first_coord_increases p.2 (C.σ p.2 p.1))) (m p) (additivity_defect x v p)) := by
  simp only [multivariate_eval, state_type_bounded_approximation_arrays, ← sum_prod_distrib_finite, sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_curry_pair_type]
  swap
  · intro u hu
    refine sum_eq_zero fun v _ => sum_eq_zero fun m _ => by_contra fun n => hu ?_
    simp only [mul_eq_zero, not_or, pair_index_to_nat, prod_mul_distrib, prod_ite_eq_ite_all] at n
    have ok := prop_to_field_indicator_nonzero_implies_true n.1.1
    obtain rfl : y = curry_at_pair e₁ e₂ e₃ c u m := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact u_uniqueness e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2) n.2
  refine sum_congr rfl fun v _ => (sum_curry_pair _).trans (sum_congr rfl fun m _ => ?_)
  simp only [pair_index_to_nat, prod_mul_distrib, prod_ite_eq_ite_all, Sum.elim_inl, Sum.elim_inr, equiv_pointwise_condition_iff_global e₁ e₂ e₃ hk h C, C.eval_on_u hk,
    Fintype.prod_prod_type, Bool.cond_true, Bool.cond_false]
  rw [mul_comm]
  change valuation_adic_condition y * (ite_one_zero (y = C.lift_to_pair_construction e₁ e₂ e₃ c m) * ∏ j, ∏ s, constraint_poly_masking_complexity_framework A _ _ (m (j, s)) (additivity_defect x v (j, s))) = _
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain rfl := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul z)
  refine (eval_eq_shifted_under_sparsity e₁ e₂ e₃ hk h C _ fun s y j i t => vanishing_under_support h2 (prod_ne_zero_iff.1 (prod_ne_zero_iff.1
    (right_ne_zero_of_mul z) y (mem_univ _)) s (mem_univ _)) j i t).trans (prop_to_field_indicator_iff ?_)
  exact ⟨fun H p => funext (H p.2 p.1), fun H s y => congrFun (H (y, s))⟩

lemma product_reindexing_via_representative (C : permutation_coding_structure π) (μ : C.homogeneous_eval_membership_relation → indexed_product_type R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, constraint_poly_masking_complexity_framework A (ite_one_zero (C.first_coord_increases p.2 p.1)) (ite_one_zero (C.first_coord_increases p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.homogeneous_eval_membership_relation, C.frame_point_map A X r (μ r) := by
  rw [prod_pair C.swap_properties]
  refine prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_swap_invariant, C.rep_section, permutation_coding_structure.frame_point_map]
  by_cases n : C.swap_pair r = r
  · simp [constraint_poly_masking_complexity_framework, n, (C.swap_eq_iff_sigma_eq _).1 n, r.2, funext_iff (α := L)]
  · have := (C.increases_toggles_under_sigma (mt (C.swap_eq_iff_sigma_eq _).2 n)).2 r.2
    simp only [n, ite_false, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
    simp [constraint_poly_masking_complexity_framework, permutation_coding_structure.swap_pair, r.2, this, mul_comm]

theorem weighted_sum_reindexing (hk : card J ≤ 2 ^ k) (h2 : support_condition_masking_complexity_framework A) (h : valid_encoding_structure_masking_complexity_framework c π) (C : permutation_coding_structure π) (x)
    (G : ((J × subexponential_growth R) × nested_bool_fin_sum_type R τ w → F) → main_structure_valuation_derivation_bounds_2) : ∑ y, G y * (multivariate_eval e₁ e₂ e₃ A c x y * valuation_adic_condition y) =
      ∑ v, ∑ μ : C.homogeneous_eval_membership_relation → indexed_product_type R w → F, G (C.lift_to_pair_construction e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.homogeneous_eval_membership_relation, C.frame_point_map A (additivity_defect x v) r (μ r) := by
  simp only [def_reindex_slice e₁ e₂ e₃ hk h2 h C, C.sum_over_invariant_functions_involution_swap_representatives, product_reindexing_via_representative, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun v _ => sum_comm.trans (sum_congr rfl fun μ _ => ?_))
  simp only [mul_left_comm (G _), sum_ite_eq_right]

lemma nonzero_coefficient_implies_existence (hk : card J ≤ 2 ^ k) (h2 : support_condition_masking_complexity_framework A) (h : valid_encoding_structure_masking_complexity_framework c π) (C : permutation_coding_structure π) {x y}
    (n : multivariate_eval e₁ e₂ e₃ A c x y * valuation_adic_condition y ≠ 0) :
    ∃ m : J × Bool → indexed_product_type R w → F, (∀ p, m p = m (C.swap_pair p)) ∧ y = C.lift_to_pair_construction e₁ e₂ e₃ c m := by
  rw [def_reindex_slice e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul n), prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma symmetry_condition_reindexing (C : permutation_coding_structure π) (x : J × Bool × L → F) :
    (ite_one_zero (∀ y i, x (y, false, i) = x (π y, true, i)) : main_structure_valuation_derivation_bounds_2) =
      ∑ v, ite_one_zero (∀ p i, additivity_defect x v p (false, i) = additivity_defect x v (C.swap_pair p) (true, i)) := by
  simp only [Prod.forall, Bool.forall_bool, forall_and, additivity_defect, permutation_coding_structure.swap_pair, ← C.comp, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false]
  exact (sum_indicator_unique_exists (fun v h y i => (h.1 y i).trans (h.2 _ i)) fun h => ⟨fun p => x (C.σ false p.1, false, p.2),
    ⟨fun y i => by simp [C.inv], fun y i => by simpa [C.inv] using h (C.σ false y) i⟩, fun v h =>
    funext fun p => by simpa [C.inv] using (h.1 (C.σ false p.1) p.2).symm⟩).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
