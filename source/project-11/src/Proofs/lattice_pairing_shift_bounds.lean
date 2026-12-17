module

public import Proofs.minkowski_epsilon_choice
public import Proofs.approximation_extension_compatibility

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
open normed_smul_metric_space
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} {c : finite_strict_complete_distance.submodule_morphism M N} {V' : N.F}

section Shift
variable {V : M.F} (h : finite_strict_complete_distance.isometric_submodule_morphism c V V')
include h
theorem pairing_shift_negation (x : M.F) : inner_product_form (c.to_module_map x) V' = -inner_product_form x V := by
  linarith [(h.H_dominates_image.step_decomposition_iff _).1 (h.step_bound_transfer x), h.up_n_eq_low_iff x]
theorem pairing_shift_mixed (x y : M.F) : inner_product_form (c.to_module_map x) (c.to_module_map y ⊞₂ V') = inner_product_form (c.to_module_map x) (c.to_module_map y) - inner_product_form x V := by
  rw [h.H_dominates_image.symm.inner_add_le_right (h.step_bound_transfer y).symm (h.step_bound_transfer x).symm, pairing_shift_negation h, sub_eq_add_neg]
theorem quadratic_form_shift_invariance : norm_from_origin V' = norm_from_origin V := (dist_zero_characterization h.H_dominates_image).1.trans (map_preserves_norm_probabilistic_independence_bounds_3 c V)
theorem pairing_shift_bilinear_expansion (x y : M.F) :
    inner_product_form (c.to_module_map x ⊞₂ V') (c.to_module_map y ⊞₂ V') = inner_product_form (c.to_module_map x) (c.to_module_map y) - inner_product_form x V - inner_product_form y V + norm_from_origin V ^ 2 := by
  have low := h.H_dominates_image.symm.mirror_add (h.step_bound_transfer x).symm h.H_dominates_image.symm.mirror_point_n
  rw [h.H_dominates_image.symm.inner_add_le_right (h.step_bound_transfer y).symm low, dist_symm_normed_cone_structure, pairing_shift_mixed h, dist_symm_normed_cone_structure _ V', add2_comm, distance_to_join_identity, quadratic_form_shift_invariance h,
    dist_symm_normed_cone_structure V', pairing_shift_negation h, dist_symm_normed_cone_structure]
  ring
theorem relation_preservation_under_shift {n n' x : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hV : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' V) (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map n) (c.to_module_map n') ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (c.to_module_map n) (c.to_module_map n') (c.to_module_map x ⊞₂ V') := by
  obtain ⟨H_dominates_image, -, eval_with_bound⟩ := map_preserves_parallel_and_between h ho hV
  exact ⟨H_dominates_image, H_dominates_image.mirror_add (triple_relation_preservation c H_dominates_image hx).1 eval_with_bound⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {Q : single_map_equivalence_data a} (hQ : Q.support_function_maximizer_membership) {E B B' C : multiplicative_submultiplicative p}
  [FiniteDimensional (ZMod p) E] (h : finite_strict_complete_distance.isometric_submodule_morphism c (step_integral Q E) V') {u v : finsupp_zmod_p p} {φ ψ : monic_homogeneous_degree_condition p}
include hQ h

theorem shifted_vector_norm_formula (le : B ≤ E) :
    norm_from_origin (c.to_module_map (step_integral Q B) ⊞₂ V') ^ 2 = product_matroid Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← inner_self_eq_norm_sq_normed_cone_structure_2, pairing_shift_bilinear_expansion h, inner_self_eq_norm_sq_normed_cone_structure_2, map_preserves_norm_probabilistic_independence_bounds_3, discriminant_of_epsilon_choice hQ, discriminant_of_epsilon_choice hQ, distance_between_epsilon_choices hQ le]
  ring
theorem pairing_lower_bound_rank (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    product_matroid Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      inner_product_form (c.to_module_map (step_integral Q B) ⊞₂ V') (c.to_module_map (step_integral Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [pairing_shift_bilinear_expansion h, discriminant_of_epsilon_choice hQ, distance_between_epsilon_choices hQ le, distance_between_epsilon_choices hQ le']
  linarith [lower_bound_distance_epsilon_choices hQ hC hC', distance_increases_under_map_probabilistic_independence_bounds c (step_integral Q B) (step_integral Q B')]
theorem pairing_nonneg_lattice_element (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ inner_product_form (c.to_module_map (Q.F u)) (c.to_module_map (step_integral Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : span_single u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [pairing_shift_mixed h, ← epsilon_choice_span_single hQ u0, distance_between_epsilon_choices hQ (sub.trans le), ← distance_between_epsilon_choices hQ sub]
  exact sub_nonneg.2 (distance_increases_under_map_probabilistic_independence_bounds c _ _)
theorem quotient_map_membership (hu : u ∈ E) (hφ : φ u ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map (Q.F u)) (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ step_integral Q (E ⊓ LinearMap.ker φ) = step_integral Q E := by rw [← epsilon_choice_sup_decomposition hQ out, span_inside_meet_kernel_eq_subspace hu hφ]
  have galois_equivariant_pair_implies_approx_sequence : c.to_module_map (step_integral Q E) = c.to_module_map (Q.F u) ⊞₂ c.to_module_map (step_integral Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := not_in_span_implies_nonzero out
    have sub : span_single u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine step_function_structure_entropy_decomposition_determinant.dist_preserving_implies_add_hom _ _ _ (h.quotient_dist_eq_when_additive ?_)
    rw [sum, ← epsilon_choice_span_single hQ u0, inner_self_eq_norm_sq_normed_cone_structure_2, dist_symm_normed_cone_structure _ (step_integral Q (span_single u)), dist_symm_normed_cone_structure (step_integral Q E), discriminant_of_epsilon_choice hQ,
      distance_between_epsilon_choices hQ sub, distance_between_epsilon_choices hQ inf_le_left, finrank_span_singleton u0, kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_2 hu hφ]
    push_cast
    ring
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← h.H_dominates_image.symm.add_assoc_under_relation (h.step_bound_transfer _).symm (h.step_bound_transfer _).symm, ← galois_equivariant_pair_implies_approx_sequence]
  exact h.H_dominates_image
theorem H_orthogonal_to_d_image (hu : u ∈ E) (boolean_component_weight : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    inner_product_form (c.to_module_map (Q.F u)) (c.to_module_map (Q.F v)) = 0 ∧
      inner_product_form (c.to_module_map (Q.F u)) (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (quotient_map_membership hQ h boolean_component_weight h₁).mirror_inner_product_nonpos (c.to_module_map (Q.F u))
  have h₃ := pairing_nonneg_lattice_element hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (nonneg_inner_F_u_F_v Q u0 fun e => h₁ (by rw [e, map_zero])).trans (distance_increases_under_map_probabilistic_independence_bounds c _ (Q.F v))
  constructor <;> linarith
theorem H_join_decomposition (hu : u ∈ E) (boolean_component_weight : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    inner_product_form (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_2 hu hφ
  have d₂ := kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_2 boolean_component_weight h₁
  have d₃ := kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_2 (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := pairing_lower_bound_rank hQ h inf_le_left inf_le_left l₁ l₂
  have le := (quotient_map_membership hQ h hu hφ).mirror_inner_product_nonpos (c.to_module_map (step_integral Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [dist_symm_normed_cone_structure, (H_orthogonal_to_d_image hQ h hu boolean_component_weight (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, dist_symm_normed_cone_structure] at le
  have n₁ := shifted_vector_norm_formula hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := shifted_vector_norm_formula hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := shifted_vector_norm_formula hQ h l₃
  have p₁ := pairing_lower_bound_rank hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := pairing_lower_bound_rank hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (midpoint_eq_of_diam_bound (le_of_sq_le_sq ?_ (norm_nonneg_normed_cone_structure_2 _)) ?_).symm⟩ <;> rw [norm_add_sq_x (_ ⊞₂ V'), zero] <;> linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
