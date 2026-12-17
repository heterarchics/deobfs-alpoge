module

public import Proofs.bounded_admissible_set
public import Proofs.bilinear_lipschitz_bound
public import Proofs.group_action_isometry

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace mirror_pair_structure

theorem drop (U : mirror_pair_structure h p ℓ A ρ o) {γ : ℝ}
    (hγ : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
      A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ perturbed_pair_set h.toExt ℓ o → ∀ z w : h.W.M.F, choice_admissibility h.toExt ρ z →
      choice_admissibility h.toExt ρ w → approximable_by_cones h.toExt {u} {z, w} →
        |U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point (A • (u ⊞₂ w))) - U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point (A • w))| ≤ A * γ := by
  intro y u h_y_le_u_sq z w hz hw hap
  obtain ⟨i, u₁, z₁, w₁, J, left_kernel_of_one_minus_eps, hzJ, h_pos_weight, hu₁, hz₁, hw₁, hnz, norm_sq_bound_6, hdu, norm_sq_eq_3, heq⟩ :=
    bilinear_lipschitz_and_group_action.cylinder_map_move_renames U h_y_le_u_sq hz hw hap
  obtain ⟨z₂, h_approx_17, z2_witness, h_approx_projection_2, det_nonzero⟩ := approximation_within_epsilon h.toExt hz₁ hzJ U.h_theta_pos
  obtain ⟨w₂, h_approx_prop_3, h_approx_projection, h_approx_scaled_proj, diagonal_neg_x⟩ := approximation_within_epsilon h.toExt hw₁ h_pos_weight U.h_theta_pos
  have hρ : 0 ≤ ρ := (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _).trans hnz
  have hθ : 0 ≤ U.θ := U.h_theta_pos.le
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast U.bound_A_jR_ge_R
  have h_single_le_sum := U.ack_bound_by_iterate_bounded_complex_field_properties
  have hmono : ρ + U.θ ≤ A * (ρ + U.θ) := le_mul_of_one_le_left (by linarith) hA
  have h_norm_bound_60 : norm_from_origin z₂ ≤ ρ + U.θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at det_nonzero
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + U.θ
    linarith
  have norm_le_rho : norm_from_origin w₂ ≤ ρ + U.θ := by
    have := dist_triangle w₂ w₁ 0
    rw [dist_comm] at diagonal_neg_x
    change dist w₁ 0 ≤ ρ at norm_sq_bound_6
    change dist w₂ 0 ≤ ρ + U.θ
    linarith
  have z_two_admissible : z₂ ∈ bounded_admissible_set h.toExt U.r' := ⟨h_approx_17, z2_witness, by linarith, J, left_kernel_of_one_minus_eps, h_approx_projection_2⟩
  have h_smul_bounded : A • w₂ ∈ bounded_admissible_set h.toExt U.r' := by
    obtain ⟨a, ha⟩ := h_approx_projection
    refine ⟨retraction_structure.scalar_mul_preserves_regular h_approx_prop_3 A, ⟨A * a, ha.smul A⟩, ?_, J, left_kernel_of_one_minus_eps, bilinear_lipschitz_and_group_action.support_subset_under_scaling A h_approx_scaled_proj⟩
    rw [normed_smul_metric_space.norm_smul_nnreal]
    exact (mul_le_mul_of_nonneg_left norm_le_rho A.2).trans h_single_le_sum
  have h_u0_le_u : is_zero_element ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) := by
    obtain ⟨h_continuous_ext, -⟩ := U.tree_weight_function
    have h0 : is_zero_element (A • (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) := (h_continuous_ext _ (U.mem i).2.1).1
    unfold is_zero_element at h0 ⊢
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ne_of_gt (show (0 : ℝ) < A by linarith))
  have key := bilinear_lipschitz_and_group_action.bilinear_approximation_error_bound (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) U.s.grid_endpoint_in_set U.u_range_countable U.tree_weight_function U.adm
    (U.mem i).2.1 h_u0_le_u hu₁ hz₁ hw₁ z_two_admissible h_approx_prop_3 h_smul_bounded hdu det_nonzero diagonal_neg_x norm_sq_eq_3 hnz norm_sq_bound_6 U.linear_log_cubic_bound U.kappa_nonneg
  rw [heq]
  have group_morphism_eq_of_hom_eq : A * U.θ * (6 * ρ + 4 * U.θ) ≤ A * U.θ * (10 * ρ + 5 * U.θ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A.2 hθ)
  linarith

end mirror_pair_structure

end spectral_character_approximation.matroid_extension
