import Proofs.eight_fold_decomposition_transfer
import Proofs.theta_series_deformation
import Proofs.gaussian_sum_height_bound
import Proofs.weighted_homogeneous_eval_4
import Proofs.wronskian_determinant_derivative

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace dependent_condition_verification

open MvPolynomial

theorem dependent [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] {G M : ℕ} {L : field_structure_def} [NumberField L] (z : theta_data_structure G M L) (hz : z.i = lift_to_extended_index L)
    (M₀ : M ≠ 0) (hM : 4 * (tower_exponent_bound_matrix_quadratic_forms G 4).factorial ∣ M) : coordinate_dependence (evaluate_period_matrix z.Ω) G := by
  intro e
  set d := tower_exponent_bound_matrix_quadratic_forms G 4
  have hN : Even 4 := by decide
  obtain ⟨Q, elliptic_curve_axioms, hQ, ratio_le_sum_cross⟩ := homogeneous_vanishing_height.zmodq_module_extension z.symm_implies hN four_ne_zero e
  obtain ⟨ρ, rfl⟩ := homogeneous_vanishing_height.homogeneous_coefficient_decomposition d Q hQ
  obtain ⟨y, hy⟩ : ∃ y, eval y (∑ m, C (ρ m) * ∏ j, X (m j) : MvPolynomial _ ℂ) ≠ 0 := by
    by_contra! h
    exact elliptic_curve_axioms (MvPolynomial.funext fun y => by simpa using h y)
  choose x hx hh using height_bounded_proportional_point_exists G 4 M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  have value : ∀ (w : (Fin d → Option (Option (Fin G))) → ℂ) l,
      ∑ m, w m * ∏ j, evaluation_2 4 z.Ω (main_result_degree_four M l) (e (m j)) = 0 ↔
        ∑ m, w m * z.i (∏ j, x l (e (m j))) = 0 := fun w l => by
    obtain ⟨c, c0, hc⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * z.i _), Finset.mul_sum, hc]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  obtain ⟨v, v1, v2, -, -⟩ := homogeneous_vanishing_height.rational_null_vector_with_bounded_height z.i (fun l (m : Fin d → _) => ∏ j, x l (e (m j)))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (homogeneous_vanishing_height.log_height_product_bound_homogeneous_vanishing_height fun _ => x l ∘ e).trans (by
      simpa using mul_le_mul_of_nonneg_left ((logHeight_comp_le _ _).trans (hh l)) d.cast_nonneg))
    (fun m => ∏ j, y (m j)) ρ (fun l => (value ρ l).1 (by simpa using ratio_le_sum_cross (main_result_degree_four M l))) (by simpa using hy)
  refine ⟨∑ m, C (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic (v m)) * ∏ j, X (m j), d, fun hP => v2 ?_, ?_, fun b => ?_⟩
  · have := congrArg (aeval y) hP
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, map_zero] at this
    simpa [hz, lift_to_extended_index] using this
  · exact IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X algebraic_closure_Q_galois_stabilizer_arithmetic (m j)) _
  · have := homogeneous_vanishing_height.density_extension_from_special_points weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 z.symm_implies hN M₀ hM e (fun m => z.i (v m))
      (fun l => (value _ l).2 (by simpa using congrArg z.i (v1 l))) ((4 : ℝ) • b)
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, Function.comp_apply]
    simpa [hz, lift_to_extended_index, evaluate_period_matrix, cone_eval_at_scaled_point] using this

end dependent_condition_verification

theorem existence_of_independent_map_eight_fold_decomposition_main_3 : existence_of_independent_map_eight_fold_decomposition_main_2 := by
  intro _ G M L _ z hz M₀ hM
  refine ⟨?_, dependent_condition_verification.dependent z hz M₀ hM⟩
  exact homogeneous_vanishing_height.free_extension_exists (p := evaluation_2 4 z.Ω) (extend_derivations_to_adjoin 4 z.Ω) (homogeneous_vanishing_height.injective_map_on_support z.symm_implies (by decide) id)
    (fun n Q => main_theorem_39 G 4 n z.Ω Q z.symm_implies)
    fun a => Function.ne_iff.1 (for_even_N four_ne_zero (by decide) z.Ω z.symm_implies a)

end matrix_quadratic_forms_2.field_jacobian_criterion_main
