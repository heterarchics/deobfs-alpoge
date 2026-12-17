import Proofs.ackermann_growth_bounds_7
import Proofs.theta_multiplier_det


noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix height_discriminant_degree_bounds

theorem capped_threshold_positivity (g : ℕ) : 0 < capped_threshold_value g := by
  unfold capped_threshold_value scaled_bound_from_C mahler_measure_bound_height_discriminant_degree_bounds
  exact lt_min (by positivity) (by norm_num)

theorem capped_threshold_upper_bound (g : ℕ) : capped_threshold_value g ≤ 1 / 2 :=
  min_le_right _ _

theorem bounded_ceiling_implies_nonvanishing_solution_gaussian_theta_transformations_3 (h : real_bound_implies_nonvanishing_solution) :
    bounded_ceiling_implies_nonvanishing_solution_gaussian_theta_transformations_2 :=
  fun g M hM => h g _ (capped_threshold_positivity g) M hM

theorem theta_transformation_implies_doubling_property (hS : theta_transformation_law_gaussian_theta_transformations_6)
    (hE : theta_implies_doubling) : doubling_implies_continuous_theta_transform_gaussian_theta_transformations_2 :=
  hE hS

theorem theta_existence_with_bound_four (hS : theta_transformation_law_gaussian_theta_transformations_6)
    (hE : theta_implies_doubling) :
    ∀ g : ℕ, 0 < 4 ∧ continuous_theta_transform_law g 2 4 :=
  fun g => ⟨by norm_num, hE hS g 2 le_rfl⟩

theorem six_hypotheses_imply_twelve_property (hL : implication_chain_1)
    (hV : implication_chain_to_level_four) (hQ : implication_chain_theta_identity)
    (hN : theta_function_identity_consequence) (hInj : even_congruence_implies_lattice_membership)
    (hnz : theta_nonvanishing_gaussian_theta_transformations_5) : automorphy_factor_determinant_identity_at_twelve := by
  have block_decomp_2 := hL hInj hnz
  have hV4 := hV level_two_theta_multiplier_holds theta_multiplier_cocycle_condition
    symplectic_generated_by_forms_gaussian_theta_transformations_3 metaplectic_lift_existence_gaussian_theta_transformations_3
    symmetric_matrix_periodicity_main unit_determinant_periodicity_property_public
  have q_ge_four := hQ level_two_theta_multiplier_holds hV4
  intro g M hM log_height_division_bound γ hγ hcong τ hτ A h hθ
  obtain ⟨hunit, rfl⟩ :=
    block_decomp_2 g M hM (dvd_trans (by norm_num : (6 : ℕ) ∣ 12) log_height_division_bound) γ hγ hcong τ hτ A h hθ
  have h0 := hN block_decomp_2 q_ge_four g M hM log_height_division_bound γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

theorem six_hypotheses_existence_with_bound_twelve (hL : implication_chain_1)
    (hV : implication_chain_to_level_four) (hQ : implication_chain_theta_identity)
    (hN : theta_function_identity_consequence) (hInj : even_congruence_implies_lattice_membership)
    (hnz : theta_nonvanishing_gaussian_theta_transformations_5) : ∀ g : ℕ, 0 < 12 ∧ automorphy_factor_determinant_identity g 12 :=
  fun g => ⟨by norm_num, six_hypotheses_imply_twelve_property hL hV hQ hN hInj hnz g⟩

theorem twelve_hypotheses_imply_all_bounds_conjunction (h4 : ackermann_growth_bound_gaussian_theta_transformations_3) (hP : ack_power_bound)
    (hD : growth_le_pow3_bound) (hc : lower_bound_on_opaque_function_gaussian_theta_transformations) (hχ : param_upper_bound_exponential)
    (hF : param_poly_exp_upper_bound) (morphism_evaluation_at_points : first_bound_implies_ackermann_le)
    (hX : second_bound_implies_ackermann_le) (left_kernel_of_one_minus_eps : third_bound_implies_ackermann_le)
    (hS : scaled_opaque_le_ackermann) (hb : factorial_reciprocal_lower_bound) (hPL : inductive_step_bound_gaussian_theta_transformations) :
    all_bounds_conjunction :=
  ⟨morphism_evaluation_at_points h4 hD hc, hX h4 hc hχ, left_kernel_of_one_minus_eps h4 hc hF, hS, hb,
    hPL h4 hP (morphism_evaluation_at_points h4 hD hc) (hX h4 hc hχ) (left_kernel_of_one_minus_eps h4 hc hF)⟩

end bounded_height_framework_2.gaussian_theta_transformations

