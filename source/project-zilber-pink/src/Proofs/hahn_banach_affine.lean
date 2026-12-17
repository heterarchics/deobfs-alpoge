import Proofs.symmetric_matrix_coefficient_param
import Proofs.moderate_growth_theta
import Proofs.exponential_series_analytic

set_option autoImplicit false
noncomputable section
namespace good_triples_height.C.affine_functional_hahn_banach
open matrix_quadratic_form_bounds Matrix Complex matrix_quadratic_form_bounds.good_uniformization_hypotheses.symmetrization_bounds approximation_growth_bounds.P.M
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework)
open approximation_growth_bounds.P (congruent_mod_n maximal_ideal_lift_condition submatrix_2 int_weight_to_lie)
variable {g : ℕ}

def height_of_nat_inv_le_two (u : congruent_mod_n g) : upper_triangle_function g × congruent_mod_n g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => theta_linear_map u p.1 + u ⬝ᵥ p.2
    map_add' := fun e e' => by simp only [Prod.fst_add, Prod.snd_add, map_add, dotProduct_add]; ring
    map_smul' := fun c e => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem affine_functional_apply (u : congruent_mod_n g) (p : upper_triangle_function g × congruent_mod_n g) : height_of_nat_inv_le_two u p = theta_linear_map u p.1 + u ⬝ᵥ p.2 := rfl
theorem affine_functional_norm_bound (u : congruent_mod_n g) : ‖height_of_nat_inv_le_two u‖ ≤ ‖theta_linear_map u‖ + g * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [affine_functional_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (((theta_linear_map u).le_opNorm _).trans (by gcongr; exact norm_fst_le p))
    ((dot_product_norm_bound_symmetrization_bounds _ _).trans ?_))
  rw [mul_assoc]; gcongr; exact norm_snd_le p

theorem hahn_banach_instance : affine_functional_hahn_banach := by
  intro g Λ a b F p hΛ hF hp
  have identity_germ : maximal_ideal_lift_condition fun u : congruent_mod_n g => ((Real.exp (g * ‖u‖) : ℝ) : ℂ) :=
    growth_bound_implies_property_moderate_growth_and_theta_summability (A := 1) (B := g) zero_le_one (by positivity) fun u => by
      rw [one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact norm_le_under_embedding u
  obtain ⟨r, hr, s⟩ := real_quadratic_operator a b hΛ (moderate_growth_mul (moderate_growth_mul hF (exp_of_dominated_function_has_moderate_growth p.2 fun _ => le_rfl)) identity_germ) hp
  have m0 := lt_min hr one_pos
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := matrix_quadratic_form_bounds.good_uniformization_hypotheses.analytic_sum_exp_series_placeholder _ _ (fun n => F (matrix_map_subtype (psi_alpha Λ a n)) * ex (matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ matrix_map_subtype b))
    (fun n => height_of_nat_inv_le_two (matrix_map_subtype (psi_alpha Λ a n))) p (min r 1) m0 (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      generalize matrix_map_subtype (psi_alpha Λ a n) = u
      have k : min r 1 * ‖height_of_nat_inv_le_two u‖ ≤ r * ‖theta_linear_map u‖ + g * ‖u‖ :=
        calc _ ≤ min r 1 * (‖theta_linear_map u‖ + g * ‖u‖) := by gcongr; exact affine_functional_norm_bound u
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (by gcongr; exact min_le_left _ _) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
      simp only [Pi.mul_apply, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp, affine_functional_apply, add_re]
      calc _ ≤ ‖F u‖ * ‖ex (u ⬝ᵥ matrix_map_subtype b)‖ * Real.exp ((theta_linear_map u p.1).re + (u ⬝ᵥ p.2).re + (r * ‖theta_linear_map u‖ + g * ‖u‖)) := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring) s)
  have e : (fun p : upper_triangle_function g × congruent_mod_n g => submatrix_2 Λ a b (fun u => F u * int_weight_to_lie p.2 u) p.1) =
      fun y => ∑' n, F (matrix_map_subtype (psi_alpha Λ a n)) * ex (matrix_map_subtype (psi_alpha Λ a n) ⬝ᵥ matrix_map_subtype b) * exp (height_of_nat_inv_le_two (matrix_map_subtype (psi_alpha Λ a n)) y) := funext fun y => by
    rw [theta_series_expansion_moderate_growth_and_theta_summability]; exact tsum_congr fun n => by simp only [int_weight_to_lie, affine_functional_apply, exp_add]; ring
  rw [e]
  refine ⟨matrix_right_inverse, fun ξ => ?_⟩
  rw [← (matrix_left_inverse ξ).tsum_eq, theta_series_expansion_moderate_growth_and_theta_summability]
  exact tsum_congr fun n => by simp only [int_weight_to_lie, affine_functional_apply, exp_add, theta_linear_map_apply _ ξ.1]; ring

end good_triples_height.C.affine_functional_hahn_banach
