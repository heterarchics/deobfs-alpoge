module

public import Mathlib

@[expose] public section

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.pushforward_distance_error_bounds

theorem error_bound_with_square_roots {T e lattice_reindexing_linear_maps Hc all_homogeneous_bounded_vanishing_limit : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e * T ^ 20 ≤ 1)
    (hs : lattice_reindexing_linear_maps ≤ 2 * T) (hc : Hc ≤ 2 * T) (hg : all_homogeneous_bounded_vanishing_limit ≤ 2 * T) :
    1 / T + 2 * (50 * e) +
        √(2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √lattice_reindexing_linear_maps) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
          50 * e * √Hc)) +
        √(2 * ((T ^ 10)⁻¹ + 50 * e * √all_homogeneous_bounded_vanishing_limit) + 2 * (100 * e * T)) ≤ 10 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have hsq : ∀ {h : ℝ}, h ≤ 2 * T → √h ≤ T := by
    intro h hh
    calc √h ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq valuation_subring_integral.le
  have s1 := hsq hs
  have s2 := hsq hc
  have main_theorem_chain_2_main_implication_chains := hsq hg
  have subspace_family_trivial : √T ≤ T := hsq (by linarith)
  have s1' := Real.sqrt_nonneg lattice_reindexing_linear_maps
  have s2' := Real.sqrt_nonneg Hc
  have sqrt_nonneg_limit := Real.sqrt_nonneg all_homogeneous_bounded_vanishing_limit
  have sqrt_nonneg_3 := Real.sqrt_nonneg T
  have t_pow_le_h_2 : (1000 : ℝ) ≤ T ^ 14 := by
    calc (1000 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
  have reduction_coordinate_height_dichotomy : e * T ^ 6 ≤ 1 / 1000 := by
    have valuation_power_ratio_2 : 0 ≤ e * T ^ 6 := by positivity
    have : e * T ^ 6 * T ^ 14 ≤ 1 := by rw [mul_assoc, ← pow_add]; exact he
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have field_descent_to_polynomial : (1000 : ℝ) ≤ T ^ 5 := by
    calc (1000 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have ho : (T ^ 10)⁻¹ * T ^ 5 ≤ 1 / 1000 := by
    rw [show (T ^ 10)⁻¹ * T ^ 5 = (T ^ 5)⁻¹ by field_simp]
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) field_descent_to_polynomial
  have surj_witness_3 : (T ^ 10)⁻¹ * T ^ 2 ≤ (T ^ 10)⁻¹ * T ^ 5 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)
  have implies_chain_step : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have not_in_t1 : T ≤ T ^ 6 := by simpa using pow_le_pow_right₀ analytic_approx (show 1 ≤ 6 by norm_num)
  have h_counting_eq : e * T ^ 3 ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left implies_chain_step he0
  have h_index_one_identity : e * T ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left not_in_t1 he0
  have t2 : T ^ 3 * (e * √lattice_reindexing_linear_maps) * T ^ 2 ≤ e * T ^ 6 := by
    have : T ^ 3 * (e * √lattice_reindexing_linear_maps) * T ^ 2 = (e * T ^ 5) * √lattice_reindexing_linear_maps := by ring
    rw [this]
    calc (e * T ^ 5) * √lattice_reindexing_linear_maps ≤ (e * T ^ 5) * T := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = e * T ^ 6 := by ring
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : e * (1 + T ^ 3) * √T * T ^ 2 ≤ 2 * (e * T ^ 6) := by
    have a1 : 1 + T ^ 3 ≤ 2 * T ^ 3 := by nlinarith [pow_le_pow_right₀ analytic_approx (show 0 ≤ 3 by norm_num)]
    calc e * (1 + T ^ 3) * √T * T ^ 2 ≤ e * (2 * T ^ 3) * T * T ^ 2 := by gcongr
      _ = 2 * (e * T ^ 6) := by ring
  have symplectic_action_implies_matrix_en : e * √Hc * T ^ 2 ≤ e * T ^ 3 := by
    calc e * √Hc * T ^ 2 ≤ e * T * T ^ 2 := by gcongr
      _ = e * T ^ 3 := by ring
  have height_decrease_and_nor_bound_conclusion : e * √all_homogeneous_bounded_vanishing_limit * T ^ 2 ≤ e * T ^ 3 := by
    calc e * √all_homogeneous_bounded_vanishing_limit * T ^ 2 ≤ e * T * T ^ 2 := by gcongr
      _ = e * T ^ 3 := by ring
  have fraction_surj : T / (2 * T ^ 3) * T ^ 2 = 1 / 2 := by field_simp
  have hA : 2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √lattice_reindexing_linear_maps) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
      50 * e * √Hc) ≤ (2 / T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have ex : 2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √lattice_reindexing_linear_maps) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
        50 * e * √Hc) * T ^ 2 = 4 * ((T ^ 10)⁻¹ * T ^ 5) + 200 * (T ^ 3 * (e * √lattice_reindexing_linear_maps) * T ^ 2) +
        2 * (T / (2 * T ^ 3) * T ^ 2) + 100 * (e * (1 + T ^ 3) * √T * T ^ 2) + 100 * (e * √Hc * T ^ 2) := by ring
    rw [ex]
    linarith
  have hB : 2 * ((T ^ 10)⁻¹ + 50 * e * √all_homogeneous_bounded_vanishing_limit) + 2 * (100 * e * T) ≤ (1 / T) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    have ex : (2 * ((T ^ 10)⁻¹ + 50 * e * √all_homogeneous_bounded_vanishing_limit) + 2 * (100 * e * T)) * T ^ 2 =
        2 * ((T ^ 10)⁻¹ * T ^ 2) + 100 * (e * √all_homogeneous_bounded_vanishing_limit * T ^ 2) + 200 * (e * T ^ 3) := by ring
    rw [ex]
    linarith
  have valuation_module := (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have growth_factor_expr := (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have h_sc_le : 2 * (50 * e) ≤ 1 / T := by
    rw [le_div_iff₀ valuation_subring_integral]; linarith
  have : 1 / T + 1 / T + 2 / T + 1 / T ≤ 10 / T := by
    have e1 : 1 / T + 1 / T + 2 / T + 1 / T = 5 / T := by ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by norm_num) valuation_subring_integral.le
  linarith

end spectral_character_approximation.jacobian_chart_compatibility_lifting.pushforward_distance_error_bounds
