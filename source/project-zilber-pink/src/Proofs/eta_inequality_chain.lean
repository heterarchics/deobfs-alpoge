import Proofs.diophantine_sieve_data

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.sum_index_type
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

theorem one_plus_eta_sq_bound {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have g_inverse_lipschitz : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem inequality_chain_bound_smooth_number_sieve_bounds : witness_parameter_bounds_prop := by
  intro A d n W
  have hB := W.h_growth_conditions_2
  have t_ge_twenty : (20 : ℝ) ≤ W.t := by
    have h := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have bound_iterated : 1 ≤ W.b := by have := hB.b_lower_bound; omega
  have hη : inv_sq W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have h_pos_3 : 0 < inv_sq W.t := by rw [hη]; positivity
  have h_eta_le_t : inv_sq W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have log_sq_lower_bound : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have h_sc_bound_2 : inv_sq W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left log_sq_lower_bound h_pos_3.le]
  have sc_v_lt_quarter : inv_sq W.t < 1 / 4 := by linarith
  have log_w_lower_bound : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) bound_iterated
    rw [pow_one] at this
    linarith
  have h_log_pos_2 : 0 < W.t ^ W.b := by linarith
  have hs := second_moment_approximation_bound (θ := 1 / 2) (η := inv_sq W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h_pos_3 sc_v_lt_quarter h_log_pos_2
  have hmem := elements_of_set_bounded (θ := 1 / 2) (η := inv_sq W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    h_pos_3 sc_v_lt_quarter h_log_pos_2
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := module_map_teichmuller.approximation_sandwich_bounds.sum_squared_lo_sandwich h_pos_3 sc_v_lt_quarter hΛ
  have hk : entropy_bound_function W.t W.Λ = ∑ l ∈ sequence_finset (1 / 2) (inv_sq W.t) (W.t ^ W.b),
      probabilistic_independence_bounds.lo (inv_sq W.t) l ^ 2 * probabilistic_independence_bounds.log_ratio_expr (inv_sq W.t) := rfl
  have k_le_x_pow_nine : module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ = module_map_teichmuller.energy_sum (inv_sq W.t)
      (sequence_finset (1 / 2) (inv_sq W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : entropy_bound_function W.t W.Λ ≤ module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ∧
      module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ≤ (1 + inv_sq W.t) ^ 2 * entropy_bound_function W.t W.Λ := hX
  have h_log_pow_bound : W.t ^ W.b ≤ ((nat_ceil_pow W.b W.t : ℕ) : ℝ) := le_nat_ceil_pow
  have log_pow_ceil_lt_log : ((nat_ceil_pow W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one h_log_pos_2.le
  set L := W.t ^ W.b with hL
  set K := entropy_bound_function W.t W.Λ with hK
  set X := module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ with h_ratio_quantity_eq
  set η := inv_sq W.t with eta_def_2
  set lam := ((nat_ceil_pow W.b W.t : ℕ) : ℝ) with is_homogeneous_2
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have h_eta_bound : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have h_quadratic_bound_4 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have h_k_bound_3 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have existence_algebraic_additive_map : 0 ≤ lam := by positivity
  have h_sq_bound : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have ackermann3_lower_bound : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right ackermann3_lower_bound K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left h_k_bound_3 (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (one_plus_eta_sq_bound h_pos_3.le h_sc_bound_2) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul h_log_pow_bound h_log_pow_bound h_log_pos_2.le existence_algebraic_additive_map
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end bounded_height_framework.E.diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.sum_index_type
