import Proofs.valuation_approximation

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.flat_approximation_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

theorem polynomial_inequality_eta {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have ratio_bilinear_derivation_difference : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem inequality_chain_bound_smooth_number_sieve_bounds : witness_parameter_bounds_prop := by
  intro A d n W
  have hB := W.h_growth_conditions
  have t_ge_twenty : (20 : ℝ) ≤ Real.log W.J := by
    have h := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < Real.log W.J := by linarith
  have g23_has_valuation_one : 1 ≤ W.b := by have := hB.b_lower_bound; omega
  have hη : inverse_log_squared W.J = (Real.log W.J ^ 2)⁻¹ := by
    show (Real.log W.J)⁻¹ ^ 2 = _
    rw [inv_pow]
  have h_pos_2 : 0 < inverse_log_squared W.J := by rw [hη]; positivity
  have h_eta_le_t : inverse_log_squared W.J * Real.log W.J ^ 2 = 1 := by rw [hη]; field_simp
  have log_sq_lower_bound : (400 : ℝ) ≤ Real.log W.J ^ 2 := by nlinarith
  have h_sc_bound : inverse_log_squared W.J ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left log_sq_lower_bound h_pos_2.le]
  have sc_v_lt_quarter : inverse_log_squared W.J < 1 / 4 := by linarith
  have log_w_lower_bound : (20 : ℝ) ≤ Real.log W.J ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log W.J) g23_has_valuation_one
    rw [pow_one] at this
    linarith
  have h_log_pos_2 : 0 < Real.log W.J ^ W.b := by linarith
  have hs := second_moment_approximation (θ := 1 / 2) (η := inverse_log_squared W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    h_pos_2 sc_v_lt_quarter h_log_pos_2
  have hmem := finset_element_bounds (θ := 1 / 2) (η := inverse_log_squared W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    h_pos_2 sc_v_lt_quarter h_log_pos_2
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := module_map_teichmuller.approximation_sandwich_bounds.sum_lo_squared_sandwich h_pos_2 sc_v_lt_quarter hΛ
  have hk : node_ceil_bound W.J W.Λ = ∑ l ∈ sequence_finset (1 / 2) (inverse_log_squared W.J) (Real.log W.J ^ W.b),
      probabilistic_independence_bounds.lo (inverse_log_squared W.J) l ^ 2 * probabilistic_independence_bounds.eval_option_pl_u (inverse_log_squared W.J) := rfl
  rw [← hk] at hs
  replace hX : node_ceil_bound W.J W.Λ ≤ module_map_teichmuller.energy_sum (inverse_log_squared W.J) W.Λ ∧
      module_map_teichmuller.energy_sum (inverse_log_squared W.J) W.Λ ≤ (1 + inverse_log_squared W.J) ^ 2 * node_ceil_bound W.J W.Λ := hX
  have h_log_pow_bound : Real.log W.J ^ W.b ≤ ((log_pow_ceil W.b W.J : ℕ) : ℝ) := log_pow_le_log_pow_ceil
  have log_pow_ceil_lt_log : ((log_pow_ceil W.b W.J : ℕ) : ℝ) < Real.log W.J ^ W.b + 1 := Nat.ceil_lt_add_one h_log_pos_2.le
  set L := Real.log W.J ^ W.b with hL
  set K := node_ceil_bound W.J W.Λ with hK
  set X := module_map_teichmuller.energy_sum (inverse_log_squared W.J) W.Λ with h_ratio_quantity_eq
  set η := inverse_log_squared W.J with eta_def
  set lam := ((log_pow_ceil W.b W.J : ℕ) : ℝ) with is_homogeneous
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have h_eta_bound : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have h_quadratic_bound_3 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have h_k_bound : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have existence_algebraic_additive_map : 0 ≤ lam := by positivity
  have h_sq_bound : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have ackermann3_lower_bound : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / Real.log W.J ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right ackermann3_lower_bound K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left h_k_bound (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (polynomial_inequality_eta h_pos_2.le h_sc_bound) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul h_log_pow_bound h_log_pow_bound h_log_pos_2.le existence_algebraic_additive_map
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end bounded_height_framework.E.flat_approximation_data
