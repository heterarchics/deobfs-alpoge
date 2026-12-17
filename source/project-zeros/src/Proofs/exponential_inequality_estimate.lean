module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Proofs.exponential_ratio_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.exponential_inequality_estimates

theorem main_inequality_estimate_exponential_inequality_estimates {β scaled_power_matrix combined_structural_conditions_analytic_coordinate_subalgebra T lattice_height_bound η t polynomial_growth_closure rho_val lo hi k Or ny h_finite_place_log epsilon_param_3 ε tau_f_in_valuation_ring : ℝ}
    (hβ : 0 < β) (h_key_result_3 : β ≤ scaled_power_matrix) (h_combined_conditions : 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (hT : 100 ≤ T) (hθ₀ : 0 ≤ lattice_height_bound) (hX : lattice_height_bound + T⁻¹ < 1)
    (h_cc_nonzero : 0 < η) (hη : η ≤ 1 / 50) (h_eta_support : η⁻¹ ≤ combined_structural_conditions_analytic_coordinate_subalgebra)
    (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra) (h_rho_nonneg : 0 ≤ polynomial_growth_closure) (hPb : polynomial_growth_closure ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3) (h_nonneg_18 : 0 ≤ rho_val) (h_bound_59 : rho_val ≤ combined_structural_conditions_analytic_coordinate_subalgebra ^ 3)
    (h_lo_nonneg_2 : 0 ≤ lo) (hlo : rho_val * lo ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra) (h_ratio_nonneg : 0 ≤ hi) (hhi : hi ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra) (hk : 0 ≤ k)
    (hOr : Or = k * scaled_power_matrix * (hi * lattice_height_bound + β * T ^ 2 * T ^ (-8 : ℤ)))
    (norm_nonneg_shifted : 0 ≤ ny) (hny : ny ^ 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (h_choose_second : 0 ≤ h_finite_place_log) (log_lead_exists : h_finite_place_log ^ 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (h_nonneg_45 : 0 ≤ epsilon_param_3) (h_norm_pos_2 : epsilon_param_3 ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra)
    (hε : ε = (1 - Real.exp (-η)) * β)
    (equiv_left_ne_zero : tau_f_in_valuation_ring = rho_val * (lo * lattice_height_bound + 20 * β * T ^ (-20 : ℤ) + Or / (k * scaled_power_matrix)) + β * (ny + 1) * T ^ (-8 : ℤ) +
      β * Or / (k * scaled_power_matrix ^ 2)) :
    t * lattice_height_bound + polynomial_growth_closure * (20 * β * T ^ (-20 : ℤ)) + 4 * T ^ (-9 : ℤ) * (t * h_finite_place_log + ε * ny) +
        epsilon_param_3 * √(ε ^ 2 * ((ny + 1) * T ^ (-8 : ℤ)) +
          2 * ε * (tau_f_in_valuation_ring + t * h_finite_place_log * (4 * T ^ (-9 : ℤ) + √(2 * Or / k) / scaled_power_matrix))) ≤
      ε * (100 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 * (lattice_height_bound + T⁻¹) ^ ((1 : ℝ) / 8)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have hz : ∀ n : ℕ, T ^ (-(n : ℤ)) = T⁻¹ ^ n := fun n => by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have opaque_ten_hypothesis_implication_chain : T ^ (-8 : ℤ) = T⁻¹ ^ 8 := hz 8
  have bilinear_vanishing_main_implication : T ^ (-9 : ℤ) = T⁻¹ ^ 9 := hz 9
  have frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : T ^ (-20 : ℤ) = T⁻¹ ^ 20 := hz 20
  have nonzero_weight_existence_main_implication_chains_2 : β * T ^ 2 * T ^ (-8 : ℤ) = β * T⁻¹ ^ 6 := by
    rw [opaque_ten_hypothesis_implication_chain]
    have hTs : T * T⁻¹ = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
    calc β * T ^ 2 * T⁻¹ ^ 8 = β * (T * T⁻¹) ^ 2 * T⁻¹ ^ 6 := by ring
      _ = β * T⁻¹ ^ 6 := by rw [hTs]; ring
  rw [nonzero_weight_existence_main_implication_chains_2] at hOr
  rw [opaque_ten_hypothesis_implication_chain, frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant] at equiv_left_ne_zero
  rw [opaque_ten_hypothesis_implication_chain, bilinear_vanishing_main_implication, frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
  have hs0 : 0 < T⁻¹ := inv_pos.mpr valuation_subring_integral
  generalize T⁻¹ = s at hs0 hX hOr equiv_left_ne_zero ⊢
  have hu0 : 0 < lattice_height_bound + s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set w := (lattice_height_bound + s) ^ ((1 : ℝ) / 8) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu0 _
  have hw1 : w < 1 := Real.rpow_lt_one hu0.le hX (by norm_num)
  have j_inv_cubed_eq : w ^ 8 = lattice_height_bound + s := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have exists_lift_with_decomposition : w ^ 2 ≤ w := pow_le_of_le_one hw0.le hw1.le (by norm_num)
  have h_lift_decomposition : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  have huw : lattice_height_bound + s ≤ w ^ 4 := by
    rw [← j_inv_cubed_eq]; exact pow_le_pow_of_le_one hw0.le hw1.le (by norm_num)
  obtain ⟨hc0, c_lt_two_pow⟩ := exp_neg_eta_bounds h_cc_nonzero hη h_eta_support
  have hε0 : 0 < ε := by rw [hε]; positivity
  have beta_upper_bound_2 : β ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra * ε := by
    rw [hε]; linarith [mul_le_mul_of_nonneg_right c_lt_two_pow hβ.le]
  have ny_le_bound : ny ≤ combined_structural_conditions_analytic_coordinate_subalgebra := le_of_sq_le_and_one_le norm_nonneg_shifted h_combined_conditions hny
  have h_sup_norm_le_one : h_finite_place_log ≤ combined_structural_conditions_analytic_coordinate_subalgebra := le_of_sq_le_and_one_le h_choose_second h_combined_conditions log_lead_exists
  have h_det_unit : hi * lattice_height_bound + β * s ^ 6 ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra * (lattice_height_bound + s) := by
    have h1 : hi * lattice_height_bound ≤ β * combined_structural_conditions_analytic_coordinate_subalgebra * lattice_height_bound := mul_le_mul_of_nonneg_right hhi hθ₀
    have h2 : β * s ^ 6 ≤ β * s := mul_le_mul_of_nonneg_left (pow_le_of_le_one hs0.le hs1 (by norm_num)) hβ.le
    have h3 : β * s ≤ β * s * combined_structural_conditions_analytic_coordinate_subalgebra := le_mul_of_one_le_right (by positivity) h_combined_conditions
    linarith
  obtain ⟨h_tuple_decomp, destructured_component, -, h_one_le_pow_8, h_obtain_result_5, last_component_4⟩ :=
    composite_ratio_bounds hβ h_key_result_3 h_combined_conditions hk hu0 j_inv_cubed_eq (by positivity) h_det_unit hOr
  subst equiv_left_ne_zero
  exact large_expression_upper_bound hβ h_combined_conditions hs0 hθ₀ hX hw0.le huw h_lift_decomposition exists_lift_with_decomposition hε0 beta_upper_bound_2 height_of_finite_family_nonneg ht hPb h_bound_59 hlo norm_nonneg_shifted ny_le_bound
    h_choose_second h_sup_norm_le_one h_norm_pos_2 h_tuple_decomp destructured_component h_one_le_pow_8 h_obtain_result_5 last_component_4

end spectral_character_approximation.lattice_approximation_and_height_bounds.exponential_inequality_estimates
