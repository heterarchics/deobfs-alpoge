import Proofs.quadratic_form_nonvanishing
import Proofs.growth_bound_predicates_2
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
open Matrix Complex Filter Topology
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level image_density_property uniformly_expressible_family shift_le_out auxiliary_structure_parametric_polynomial_construction_3)
open N (is_good_transform is_fixed_point_condition)
open N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (inverse_branch_def inverse_branch_satisfies_equation co_exp_ad_eq_xi trace_via_single_entries hom_composition_action e2_is_unit norm_identity_upper_half_plane e2_at_zero_is_one family_in_subalgebra real_inverse_unique analytic_composition_real_to_complex indicator_nnreal_module_map_teichmuller)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (vector_x gamma_decomposition_galois_analytic_approximation zero_mem_V)
open U
open scoped N.special_point_condition
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (prod_X_sub_C digit_weighted_with_piecewise_gamma E E_relates_diag_y0_diag_y e2_continuity eq_real_to_complex eigenvector_pm_and)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}
variable (hy : y ∈ D.X)
include hy
variable {a : D.cone_data_approximation_admissibility} {c : vec_2 a.m ℝ}
omit hy
theorem hypothesis_d_holds : hypothesis_d_matrix_determinant_diophantine_approximation := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [quadratic_form_equals_bilinear] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have weight_bound_mul : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := preconnected_nonvanishing_implies_solution hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (option_elim_position_map hy (single_entry_nonneg j) _ (by simpa using k)).elim fun _ t => nonzero_phragmen_lindelof_decay hy t) fun k => by
        rw [← norm_ne_zero_iff, norm_factorization_phragmen_lindelof_decay hy, G, exponential_linearity, linear_combination_single_basis_phragmen_lindelof_decay, show (I * (2 * ζ.im : ℝ)) • unit_conjugate (int_to_real_matrix_map (a.N j)) =
          (2 * I) • unit_conjugate (ζ.im • int_to_real_matrix_map (a.N j)) from funext fun i => by simp only [unit_conjugate, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (weight_positive_phragmen_lindelof_decay hy).ne' (norm_ne_zero_iff.2 (determinant_nonvanishing_phragmen_lindelof_decay hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((matrix_entry_bound_conjTranspose hy).twisted_form_nonneg (int_to_real_matrix_map (a.N j))))
        rw [N.A.quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => inverse_branch_satisfies_equation (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => inverse_branch_def y (G a (Pi.single j 1) z), fun t => ‖valuation_subring_compatibility_p_adic_valuation_galois_3 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / inner_product_of_Z_up D y,
    (cone_constant_one_identity hy j).atTop_div_const (weight_positive_phragmen_lindelof_decay hy), ?_, fun f hf z m => (analyticity_of_composed_function hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(G_single_coefficient a j z).subst (motive := fun g => is_fixed_point_condition D g y _) (T' z m), by
      rw [← G_single_coefficient, abs_le_one_cases hy (T' z m), div_mul_cancel₀ _ (weight_positive_phragmen_lindelof_decay hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have intermediate_field_witness : δ ≤ 1 := by nlinarith
  have k := norm_inequality_via_pointwise_bound hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have matrix_right_inverse := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have matrix_left_inverse := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at matrix_right_inverse
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_at_zero_equals] at k
  refine (le_div_iff₀ (weight_positive_phragmen_lindelof_decay hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (weight_positive_phragmen_lindelof_decay hy).le) k)
  push_cast
  nlinarith⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
