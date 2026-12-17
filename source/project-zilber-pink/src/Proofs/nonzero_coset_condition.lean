import Proofs.symmetric_matrix_coefficient_param
import Proofs.moderate_growth_theta

set_option autoImplicit false
noncomputable section
namespace good_triples_height.C.nonvanishing_on_set_homogeneous_polynomial_nonvanishing
open matrix_quadratic_form_bounds Matrix Complex matrix_quadratic_form_bounds.good_uniformization_hypotheses.symmetrization_bounds approximation_growth_bounds approximation_growth_bounds.P approximation_growth_bounds.P.M
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework)

theorem nz (twisted_eval_hom : p_henselian_ring_conditions) : nonvanishing_on_set_homogeneous_polynomial_nonvanishing := by
  intro g M hM v boolean_component_weight z α hα hz h
  have hΛ : iterated_power_tower_bounded_height_finiteness 2 (g + 8) ≤ M / 2 := by
    have : 2 * iterated_power_tower_bounded_height_finiteness 2 (g + 8) ≤ M := (Nat.mul_le_pow (a := 2) (by norm_num) _).trans hM.1
    omega
  have h2 : (2 : ℝ) ≤ (M / 2 : ℕ) := by exact_mod_cast le_trans (by omega) ((iterate_extensive 2 (g + 8)).trans hΛ)
  obtain ⟨b, rfl⟩ : ∃ b : Fin g → ℝ, z = sym v *ᵥ matrix_map_subtype α + matrix_map_subtype b :=
    ⟨fun j => (z j).re - ((sym v).map re *ᵥ α) j, funext fun j => Complex.ext (by simp [mulVec, dotProduct])
      (by simpa [mulVec, dotProduct] using congrFun hz j)⟩
  have k := (twisted_eval_hom g (M / 2) α b [] hΛ hα (by simp) v boolean_component_weight).2.1
  have t : ∀ F, section_retraction_structure M 0 0 F v = submatrix_2 (M / 2) 0 0 F v := fun F => by
    unfold section_retraction_structure; congr <;> funext j <;> simp
  have e : submatrix_2 (M / 2) α b (fun _ => 1) v = ex (matrix_map_subtype α ⬝ᵥ sym v *ᵥ matrix_map_subtype α / 2 + matrix_map_subtype α ⬝ᵥ matrix_map_subtype b) *
      section_retraction_structure M 0 0 (int_weight_to_lie ((2 * Real.pi * I) • (sym v *ᵥ matrix_map_subtype α + matrix_map_subtype b))) v := by
    rw [t, theta_series_expansion_moderate_growth_and_theta_summability, theta_series_expansion_moderate_growth_and_theta_summability, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have c0 : matrix_map_subtype (0 : Fin g → ℝ) = 0 := funext fun _ => ofReal_zero
    rw [show matrix_map_subtype (psi_alpha (M / 2) α n) = matrix_map_subtype α + matrix_map_subtype (psi_alpha (M / 2) 0 n) from funext fun j => by simp [matrix_map_subtype, psi_alpha], c0]
    generalize matrix_map_subtype (psi_alpha (M / 2) 0 n) = w
    simp only [int_weight_to_lie, ex, theta_linear_map_apply, one_mul, ← exp_add, dotProduct_zero, dotProduct_smul, smul_eq_mul, add_dotProduct,
      dotProduct_add, mulVec_add, symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 (sym_is_symmetric_symmetrization_bounds v) (matrix_map_subtype α) w]
    congr 1; ring
  simp only [List.map_nil, List.prod_nil, if_true, e, h, mul_zero, zero_div, zero_sub, norm_neg, norm_one] at k
  rw [le_div_iff₀ (by linarith)] at k
  linarith

end good_triples_height.C.nonvanishing_on_set_homogeneous_polynomial_nonvanishing
