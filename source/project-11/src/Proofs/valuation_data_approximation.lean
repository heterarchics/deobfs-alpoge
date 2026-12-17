module

public import Proofs.valuation_compatible_triple
import Proofs.morphism_approximation_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem z_component_formula : (choose_valuation_data p h j θ ϱ).z = step_function_truncate (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).bounded_shift θ) :=
  (p_power_coupling_exists p h j θ ϱ).z
theorem z_components_approximate_n {x} (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' x) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (choose_valuation_data p h j θ ϱ).z (choose_valuation_data p h j θ ϱ).z' x :=
  (p_power_coupling_exists p h j θ ϱ).step_bound_transfer hx
theorem box_product_projection_bound : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (choose_valuation_data p h j θ ϱ).z ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (choose_valuation_data p h j θ ϱ).z' :=
  (p_power_coupling_exists p h j θ ϱ).eval_with_bound
theorem approximation_under_equivalence {u u'} (hu : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (h₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels u u' n) (h₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels u u' n') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels u u' (choose_valuation_data p h j θ ϱ).z ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels u u' (choose_valuation_data p h j θ ϱ).z' :=
  (p_power_coupling_exists p h j θ ϱ).relation_from_ordered_pair hu h₁ h₂
theorem construction_commutes_with_homomorphism (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)
    (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (finite_strict_complete_distance.cone_maps_to_cone φ hφ n) (finite_strict_complete_distance.cone_maps_to_cone φ hφ n')) :
    (choose_valuation_data p h' j θ ϱ).z = finite_strict_complete_distance.cone_maps_to_cone φ hφ (choose_valuation_data p h j θ ϱ).z ∧
      (choose_valuation_data p h' j θ ϱ).z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ (choose_valuation_data p h j θ ϱ).z' := by
  have hz : (choose_valuation_data p h' j θ ϱ).z = finite_strict_complete_distance.cone_maps_to_cone φ hφ (choose_valuation_data p h j θ ϱ).z := by
    rw [z_component_formula, z_component_formula]
    exact (map_commutes_with_coupling_construction _ _ _ _ _ θ n).symm
  exact ⟨hz, (p_power_coupling_exists p h' j θ ϱ).component_equality_from_relation (hz ▸ (isometry_preserves_relation_iff φ hφ).2 (choose_valuation_data p h j θ ϱ).H_dominates_image)
    ((isometry_preserves_ternary_relation_iff φ hφ).2 (box_product_projection_bound h j θ ϱ).2)⟩
theorem distance_bound_for_construction (hM : M.top_val = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (choose_valuation_data p h j θ ϱ).z) n ≤ dist n (n.truncate_step ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (choose_valuation_data p h j θ ϱ).z') n' ≤ dist n (n.truncate_step ϱ) + 2 / p ^ j := by
  simpa using (p_power_coupling_exists p h j θ ϱ).tree_dist_le_step_dist hM (inv_ne_zero (inverse_power_nonzero_probabilistic_independence_bounds_2 p j) ∘ (inv_inv _).trans)
    (abs_le.2 ⟨by linarith [hθ.1], hθ.2.le⟩) (ϱ := ϱ) (by rw [mul_comm]; simp)
theorem triangle_inequality_with_truncation (h_top_val_eq_one : M.top_val = 1) {x y : M.F} {η : ℝ} (hxy : ∀ t, valued_lattice.join_meet_val_diff (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.truncate_step A) + dist y (y.truncate_step A) + 2 * A * √η :=
  step_function_structure_entropy_decomposition_determinant.dist_bound_via_truncation_orthogonal_pair_lattice_steps_2 hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem existence_of_finite_partition_approximation (hM : M.top_val = 1) (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β) (ξ : linear_recurrence_and_polynomial_bounds p M)
    (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (α ⊞₂ β) (α' ⊞₂ β') (ξ.support_pair t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ j_lower_bound J : ℕ, 0 < J ∧ ∀ ϱ ≥ j_lower_bound, ∀ j, ∃ (e : matrix_step_filtration_foundations.pair_with_step_bound M) (c : Fin J → matrix_step_filtration_foundations.pair_with_step_bound M),
      (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (α ⊞₂ β) (α' ⊞₂ β') S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = step_function_truncate R (κ • (α ⊞₂ β))) ∧
      (∀ i, compatible_triple e (c i) fun m => choose_valuation_data p H.orthogonality_pair j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.proj_map_x j s (c i)) (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨j_lower_bound, J, left_kernel_of_one_minus_eps, main⟩ := equidistribution_covering_bound (p := p) hM H hβ ξ hξ s hε
  refine ⟨j_lower_bound, J, left_kernel_of_one_minus_eps, fun ϱ h_kernel_cond j => ?_⟩
  obtain ⟨e, c, κ, R, -, he, hc, of_target⟩ := main ϱ h_kernel_cond j
  exact ⟨e, c, he.mem_map_sub, ⟨κ, R, by rw [he.z, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]⟩, hc, of_target⟩
theorem lower_bound_via_homomorphism_image (hM : M.top_val = 1) (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β) (ξ : linear_recurrence_and_polynomial_bounds p M)
    (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (α ⊞₂ β) (α' ⊞₂ β') (ξ.support_pair t)) (s : OnePoint K) (d : finite_strict_complete_distance.submodule_morphism M N)
    (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (α ⊞₂ β)) (d.to_module_map (α' ⊞₂ β'))) (z : N.F)
    (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (d.to_module_map (α ⊞₂ β)) (d.to_module_map (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ j_lower_bound : ℕ, ∀ ϱ ≥ j_lower_bound, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      inner_product_form (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p hβ j θ' ϱ))) z - ε ≤ inner_product_form (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p H.orthogonality_pair j θ ϱ))) z := by
  obtain ⟨j_lower_bound, main⟩ := approximation_bound_with_theta (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨j_lower_bound, fun ϱ h_kernel_cond j => (main ϱ h_kernel_cond j).imp fun θ hθ => ⟨hθ.1, θ, hθ⟩⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
