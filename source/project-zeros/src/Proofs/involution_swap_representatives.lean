module

public import Proofs.permutation_coding_involution

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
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
lemma involution_fixed_point_characterization (p : J × Bool) : C.swap_pair p = p ↔ C.σ p.2 p.1 = p.1 := by
  simp [swap_pair, Prod.ext_iff]
lemma involution_is_involutive_involution_swap_representatives (p : J × Bool) : C.swap_pair (C.swap_pair p) = p := by
  simp [swap_pair, C.inv]
lemma dirichlet_cross_term (p : J × Bool) : C.swap_pair (C.swap_pair p) = p ∧ (C.swap_pair p = p → ¬ C.first_coord_increases p.2 p.1) ∧
    (C.swap_pair p ≠ p → (¬ C.first_coord_increases (C.swap_pair p).2 (C.swap_pair p).1 ↔ ¬ ¬ C.first_coord_increases p.2 p.1)) := by
  exact ⟨C.involution_is_involutive_involution_swap_representatives p, fun e r => C.implies_sigma_moves r ((C.involution_fixed_point_characterization p).1 e),
    fun n => not_congr (C.complement_when_moved (mt (C.involution_fixed_point_characterization p).2 n))⟩
def rep (p : J × Bool) : C.homogeneous_eval_membership_relation :=
  if h : C.first_coord_increases p.2 p.1 then ⟨C.swap_pair p, fun t => (C.complement_when_moved (C.implies_sigma_moves h)).1 t h⟩ else ⟨p, h⟩
lemma rep_is_section_of_quotient (r : C.homogeneous_eval_membership_relation) : C.rep r.1 = r := by
  simp [rep, r.2]
lemma rep_invariant_under_involution (p : J × Bool) : C.rep (C.swap_pair p) = C.rep p := by
  by_cases e : C.swap_pair p = p
  · rw [e]
  have t := C.complement_when_moved (mt (C.involution_fixed_point_characterization p).2 e)
  unfold rep
  by_cases r : C.first_coord_increases p.2 p.1 <;> simp_all [permutation_coding_structure.swap_pair, C.inv]
lemma rep_is_p_or_swap_p (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.swap_pair p := by
  unfold rep; split_ifs <;> simp

lemma sum_over_invariant_functions_reindex {V : Type} [Fintype V] (G : (J × Bool → V) → valuation_and_derivative_properties) :
    ∑ m : J × Bool → V, of_submodule (∀ p, m p = m (C.swap_pair p)) * G m =
      ∑ μ : C.homogeneous_eval_membership_relation → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun μ p => μ (C.rep p)) (fun μ ν e => funext fun r => by
    simpa [C.rep_is_section_of_quotient] using congrFun e r.1) _ _ (fun m hm => ?_) fun μ => by simp [C.rep_invariant_under_involution]).symm
  rw [negative_eq_zero fun hs => hm ⟨fun r => m r.1, funext fun p => ?_⟩, zero_mul]
  rcases C.rep_is_p_or_swap_p p with e | e <;> simp [e, ← hs]
end permutation_coding_structure

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
  (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (indexed_product_type R w ⊕ Bool × L → F) → valuation_and_derivative_properties) (c : J → Option (Bool × Fin τ) → F)

def multivariate_eval (x : J × Bool × L → F) (y : (J × subexponential_growth R) × nested_bool_fin_sum_type R τ w → F) : valuation_and_derivative_properties :=
  ∏ j, state_type_bounded_approximation_arrays e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def additivity_defect (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def permutation_coding_structure.coefficient_mod_p (C : permutation_coding_structure π) (m : J × Bool → indexed_product_type R w → F) : (J × subexponential_growth R) × nested_bool_fin_sum_type R τ w → F :=
  curry_at_pair e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def permutation_coding_structure.def_height_bounds_and_constructions_3 (C : permutation_coding_structure π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : indexed_product_type R w → F) : valuation_and_derivative_properties :=
  if C.swap_pair r = r then of_submodule (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.swap_pair r) r)))

def support_condition_masking_complexity_framework : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma nonunit_implies_zero_component (h2 : support_condition_masking_complexity_framework A) {g g' m x} (h : constraint_poly_masking_complexity_framework A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  have t0 := (binary_field_element_circuit_complexity_encoding_3 _).resolve_right t
  unfold constraint_poly_masking_complexity_framework at h
  split_ifs at h
  iterate 2 exact h2 _ (m ∘ Sum.inl) (m ∘ Sum.inr) x (by rwa [Sum.elim_comp_inl_inr]) j i t0
  rw [(prop_to_field_indicator_nonzero_implies_true h).1]; rfl

lemma pointwise_condition_iff_function_equality (hk : card J ≤ 2 ^ k) (h : permutation_encoding_structure c π) (C : permutation_coding_structure π) (y : (J × subexponential_growth R) × nested_bool_fin_sum_type R τ w → F)
    (m : J → Bool × indexed_product_type R w → F) :
    (∀ j, field_function_consistency_property e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = curry_at_pair e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun H => funext fun p => (H p.1.1).1 (p.1.2, p.2), ?_⟩
  rintro rfl j
  refine ⟨fun _ => rfl, ?_, fun t p => ?_⟩
  · simpa [funext (C.u_k_component_formula hk j _)] using (C.approximation_step_frobenius_approximation_convergence C.a).2 rfl (π⁻¹ j)
  · have : π⁻¹ j = j := Equiv.Perm.inv_eq_iff_eq.2 (h.idle j t).symm
    simp [permutation_coding_structure.u, this]

theorem def_reindex_slice (hk : card J ≤ 2 ^ k) (h2 : support_condition_masking_complexity_framework A) (h : permutation_encoding_structure c π) (C : permutation_coding_structure π) (x y) :
    multivariate_eval e₁ e₂ e₃ A c x y * well_typed_assignment y = ∑ v, ∑ m : J × Bool → indexed_product_type R w → F, of_submodule (∀ p, m p = m (C.swap_pair p)) *
      (of_submodule (y = C.coefficient_mod_p e₁ e₂ e₃ c m) *
        ∏ p, constraint_poly_masking_complexity_framework A (of_submodule (C.first_coord_increases p.2 p.1)) (of_submodule (C.first_coord_increases p.2 (C.σ p.2 p.1))) (m p) (additivity_defect x v p)) := by
  simp only [multivariate_eval, state_type_bounded_approximation_arrays, Fintype.prod_sum, Finset.sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sum_curry_pair_type]
  · refine Fintype.sum_congr _ _ fun v => ?_
    rw [sum_curry_pair]
    refine Fintype.sum_congr _ _ fun m => ?_
    simp only [slope_at_prime, prod_mul_distrib, indicator_prod_eq_forall, Sum.elim_inl, Sum.elim_inr, C.eval_on_u hk,
      Bool.cond_true, Bool.cond_false, Fintype.prod_prod_type, additivity_defect, permutation_coding_structure.coefficient_mod_p]
    rw [prop_to_field_indicator_iff (pointwise_condition_iff_function_equality e₁ e₂ e₃ hk h C y _),
      mul_comm (of_submodule (∀ p : J × Bool, m p = m (C.swap_pair p)))]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
    rw [prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul z), eval_equals_indicator e₁ e₂ e₃ hk h C _ fun s j i l t => nonunit_implies_zero_component h2
      (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul z) j (mem_univ _)) s
        (mem_univ _)) i l t]
    exact prop_to_field_indicator_iff ⟨fun H p => funext fun q => H p.2 p.1 q, fun H s j q => congrFun (H (j, s)) q⟩
  · intro U hU
    refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun M _ => ?_
    by_contra n
    have ok := fun j => prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul n) j (mem_univ j)))
    have hy : y = curry_at_pair e₁ e₂ e₃ c U M := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact hU (u_equals_config_u_under_symmetry e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2)
      (hy ▸ right_ne_zero_of_mul n))

lemma product_reindex_via_representatives (C : permutation_coding_structure π) (μ : C.homogeneous_eval_membership_relation → indexed_product_type R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, constraint_poly_masking_complexity_framework A (of_submodule (C.first_coord_increases p.2 p.1)) (of_submodule (C.first_coord_increases p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.homogeneous_eval_membership_relation, C.def_height_bounds_and_constructions_3 A X r (μ r) := by
  rw [prod_pair C.dirichlet_cross_term]
  refine Finset.prod_congr (by ext; simp) fun r _ => ?_
  rw [C.rep_invariant_under_involution, C.rep_is_section_of_quotient]
  have z : (0 : F) ≠ 1 := by decide
  by_cases e : C.swap_pair r.1 = r.1
  · simp [constraint_poly_masking_complexity_framework, permutation_coding_structure.def_height_bounds_and_constructions_3, e, (C.involution_fixed_point_characterization _).1 e, r.2, z, funext_iff]
  · have e' : C.σ r.1.2 r.1.1 ≠ r.1.1 := mt (C.involution_fixed_point_characterization _).2 e
    simp [constraint_poly_masking_complexity_framework, permutation_coding_structure.def_height_bounds_and_constructions_3, permutation_coding_structure.swap_pair, e', r.2, z, C.complement_when_moved e', C.inv, Prod.ext_iff, mul_comm]

theorem sum_product_expansion_main (hk : card J ≤ 2 ^ k) (h2 : support_condition_masking_complexity_framework A) (h : permutation_encoding_structure c π) (C : permutation_coding_structure π) (x)
    (G : ((J × subexponential_growth R) × nested_bool_fin_sum_type R τ w → F) → valuation_and_derivative_properties) : ∑ y, G y * (multivariate_eval e₁ e₂ e₃ A c x y * well_typed_assignment y) =
      ∑ v, ∑ μ : C.homogeneous_eval_membership_relation → indexed_product_type R w → F, G (C.coefficient_mod_p e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.homogeneous_eval_membership_relation, C.def_height_bounds_and_constructions_3 A (additivity_defect x v) r (μ r) := by
  simp only [def_reindex_slice e₁ e₂ e₃ hk h2 h C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun v => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (of_submodule (_ = _)), indicator_delta_right]
  simp only [mul_left_comm (G _), C.sum_over_invariant_functions_reindex, product_reindex_via_representatives]

lemma nonzero_coefficient_implies_existence (hk : card J ≤ 2 ^ k) (h2 : support_condition_masking_complexity_framework A) (h : permutation_encoding_structure c π) (C : permutation_coding_structure π) {x y}
    (n : multivariate_eval e₁ e₂ e₃ A c x y * well_typed_assignment y ≠ 0) :
    ∃ m : J × Bool → indexed_product_type R w → F, (∀ p, m p = m (C.swap_pair p)) ∧ y = C.coefficient_mod_p e₁ e₂ e₃ c m := by
  rw [def_reindex_slice e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul n), prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma symmetry_condition_reindex (C : permutation_coding_structure π) (x : J × Bool × L → F) :
    (of_submodule (∀ y i, x (y, false, i) = x (π y, true, i)) : valuation_and_derivative_properties) =
      ∑ v, of_submodule (∀ p i, additivity_defect x v p (false, i) = additivity_defect x v (C.swap_pair p) (true, i)) := by
  refine (sum_indicator_unique_exists (fun v H y i => ?_) fun H => ⟨fun q => x (C.σ false q.1, false, q.2),
    ?_, fun v H' => funext fun q => ?_⟩).symm
  · simpa [additivity_defect, permutation_coding_structure.swap_pair, C.comp] using (H (y, false) i).trans (H (C.σ false y, true) i)
  · rintro ⟨y, _ | _⟩ i <;> simp [additivity_defect, permutation_coding_structure.swap_pair, C.inv, H, ← C.comp]
  · simpa [additivity_defect, permutation_coding_structure.swap_pair, C.inv] using (H' (C.σ false q.1, false) q.2).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
