module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace entropy_and_multiconstraint_error_bounds

private lemma bin_entropy_upper_bound_entropy_and_multiconstraint_error_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ x = r ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt h0).symm⟩
  rw [Real.sqrt_sq hr.le]
  have hy : 0 < 1 - r ^ 2 := by linarith
  have ha : r * -Real.log r ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h
    have h' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  have hb : (1 - r ^ 2) * -Real.log (1 - r ^ 2) ≤ r ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos hy
    have h' : (1 - r ^ 2) * (1 - r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hy.le]
  have hc : r ^ 2 * -Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * r)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  linarith

private lemma power_inverse_cancel_right {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ a * S⁻¹ ^ (b + a) = S⁻¹ ^ b := by
  rw [pow_add, mul_comm (S⁻¹ ^ b), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, one_mul]

private lemma power_inverse_cancel_left {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ (b + a) * S⁻¹ ^ a = S ^ b := by
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, mul_one]


def onepoint_image_finset_probabilistic_independence_bounds (Y : ℕ) (S : ℝ) : ℕ := ⌊(Y : ℝ) * S⁻¹ ^ 200⌋₊

def ratio_P_n_Nprime (P n N' : ℕ) : ℝ := 2 * (P : ℝ) ^ n / N'

def entropy_sqrt_bound (S : ℝ) (P n N' : ℕ) : ℝ :=
  8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * ratio_P_n_Nprime P n N') + 4 * ratio_P_n_Nprime P n N' * (n * Real.log P))

def global_relation_ennreal (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * ratio_P_n_Nprime P n N' + 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') + 16 * (onepoint_image_finset_probabilistic_independence_bounds Y S : ℝ) / Y

def final_sqrt_bound (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * Real.sqrt (3 * global_relation_ennreal S P n Y N' ^ ((3 : ℝ) / 4) + global_relation_ennreal S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2))

def scaled_double_inverse (S : ℝ) (k : ℕ) : ℝ := 10 * S ^ 2 * ((k : ℝ)⁻¹ + (k : ℝ)⁻¹)

set_option maxHeartbeats 800000 in
theorem main_multiconstraint_bound {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (ht : S ^ 300 ≤ t) (hk : S ^ 300 ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ 300 ≤ Y) (h_diag : Y < P) (p_le_y_bound : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N') (hlq : Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) ∧
    (1 ≤ onepoint_image_finset_probabilistic_independence_bounds Y S ∧ onepoint_image_finset_probabilistic_independence_bounds Y S ≤ P ∧ onepoint_image_finset_probabilistic_independence_bounds Y S ≤ Y ∧ P ≤ Y + onepoint_image_finset_probabilistic_independence_bounds Y S ∧ 4 * onepoint_image_finset_probabilistic_independence_bounds Y S + k ≤ P ∧
      (P : ℝ) - Y ≤ S⁻¹ ^ 30 * onepoint_image_finset_probabilistic_independence_bounds Y S) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ k ≤ onepoint_image_finset_probabilistic_independence_bounds Y S ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ ratio_P_n_Nprime P n N' ∧ ratio_P_n_Nprime P n N' ≤ 1 / 8 ∧ ratio_P_n_Nprime P n N' ≤ S⁻¹ ^ 20 ∧
      0 ≤ global_relation_ennreal S P n Y N' ∧ global_relation_ennreal S P n Y N' ≤ 1) ∧
    (entropy_sqrt_bound S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * final_sqrt_bound S P n Y N' + scaled_double_inverse S k ≤ (S⁻¹ ^ 30) ^ 2 ∧ (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + S⁻¹ ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / onepoint_image_finset_probabilistic_independence_bounds Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / onepoint_image_finset_probabilistic_independence_bounds Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at p_le_y_bound ⊢
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have cover_by_balls : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [← hu]; exact power_inverse_cancel_right hS0.ne' a b
  have strict_fderiv_matrix_exp : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [← hu]; exact power_inverse_cancel_left hS0.ne' a b
  have boundary_chain_succ : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have bound_monotone_exponent : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have unit_factorization_cond : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have P_holds_for_algebra_map : ∀ m d : ℕ, u ^ (m + d) ≤ u ^ m * (1 / 100) ^ d := fun m d => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 d) (pow_nonneg hu0.le m)
  have main_implication_13 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have from_membership : (1 : ℝ) ≤ k := by linarith
  have main_hypothesis_bundle_instance : 1 ≤ t := by linarith
  have theorem_implies : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]
    exact mul_le_mul hk ht (by positivity) (by positivity)
  have reindexed_eq : (k : ℝ) ^ 4 * S ^ 1000 ≤ Y := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) main_hypothesis_bundle_instance) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) theorem_implies 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ Y := hY
  have tk_plus_one_le : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ from_membership (by norm_num)
  have h_one_le_pow_23 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ from_membership
  have h_le_pow : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have h_power_le_y : S ^ 1000 ≤ Y := le_trans (le_mul_of_one_le_left (by positivity) h_one_le_pow_23) reindexed_eq
  have log_height_nonneg_2 : (0 : ℝ) < Y := by linarith
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by linarith
  have h_commutator_mem : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul tk_plus_one_le (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ Y * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := strict_fderiv_matrix_exp 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_right reindexed_eq (pow_nonneg hu0.le 200)
  have pow_lower_bound : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have h_k4_le_k4 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left pow_lower_bound (by positivity)
  have h_infimum : (100 : ℝ) ≤ Y * u ^ 200 := by linarith
  have h_lower_bound_y_u_pow : (100 : ℝ) ≤ Y * u ^ 230 := by
    have e : S ^ 1000 * u ^ 230 = S ^ 770 := strict_fderiv_matrix_exp 230 770
    have e2 : (100 : ℝ) ≤ S ^ 770 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_right h_power_le_y (pow_nonneg hu0.le 230)
    linarith
  have hH : (onepoint_image_finset_probabilistic_independence_bounds Y S : ℝ) ≤ Y * u ^ 200 := by
    rw [← hu]; exact Nat.floor_le (by positivity)
  have h_apply_11 : Y * u ^ 200 < (onepoint_image_finset_probabilistic_independence_bounds Y S : ℝ) + 1 := by
    rw [← hu]; exact Nat.lt_floor_add_one _
  have one_le_h : (1 : ℝ) ≤ onepoint_image_finset_probabilistic_independence_bounds Y S := by linarith
  have l_maps_to_zero : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * onepoint_image_finset_probabilistic_independence_bounds Y S := by linarith
  have h_third_component_3 : (onepoint_image_finset_probabilistic_independence_bounds Y S : ℝ) ≤ Y := le_trans hH (mul_le_of_le_one_right log_height_nonneg_2.le (unit_factorization_cond 200))
  have power_eq_one : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have h_pow_four_eq : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, power_eq_one, mul_one]
  have h_bound_102 := mul_le_mul_of_nonneg_right l_maps_to_zero (pow_nonneg hu0.le 800)
  have evals_vanish : (Y : ℝ) < P := by exact_mod_cast h_diag
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [unit_factorization_cond 300]) log_height_nonneg_2.le
    linarith
  have fin_succ_lt : (1 : ℝ) ≤ 2 * Y := by linarith
  have zero_character_bounded_denominator : (0 : ℝ) < (Y : ℝ) * N' := lt_of_lt_of_le (pow_pos (by linarith) _) hq
  have linear_le_tower : 1 ≤ Real.log (2 * Y) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hln : ((n : ℝ) + 6) * Real.log (2 * Y) ≤ S / 2 := by
    have := Real.log_le_log (pow_pos (by linarith) (n + 6)) hq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hn : (n : ℝ) + 6 ≤ S / 2 := by
    have := mul_le_mul_of_nonneg_left linear_le_tower (by positivity : (0 : ℝ) ≤ n + 6)
    linarith
  have h_remaining_assumption : (n : ℝ) * Real.log P ≤ S / 2 := by
    have e := mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hP2) (Nat.cast_nonneg n)
    have e2 : 0 ≤ Real.log (2 * Y) := by linarith
    linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq
    rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' log_height_nonneg_2
  have h_pow_lower_bound_2 : (1 : ℝ) ≤ (Y : ℝ) ^ 5 := one_le_pow₀ h_r_bound_le_qy
  have h_y_inequality : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ h_r_bound_le_qy (show 5 ≠ 0 by norm_num); linarith
  have h_size_bound : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have h_one_le_pow_15 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ fin_succ_lt
  have h_find_spec_3 : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have hN' : (2 * (Y : ℝ)) ^ n ≤ N' := le_trans (le_mul_of_one_le_right (by positivity) h_size_bound) hN
  have h_n_ge_64 : 64 * (Y : ℝ) ^ 5 ≤ N' := le_trans (le_mul_of_one_le_left (by positivity) h_one_le_pow_15) hN
  have valuation_bound_submodule_2 : (0 : ℝ) < N' := by linarith
  have h_det_is_unit_3 : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right h_power_le_y (pow_nonneg hu0.le 1000)
    linarith
  have h_pow_cancel : u ^ 1000 ≤ 1 / 100 := by
    have := bound_monotone_exponent 1 1000 (by norm_num); rw [pow_one] at this; linarith
  have galois_hom_nonneg : ratio_P_n_Nprime P n N' ≤ u ^ 1000 := by
    unfold ratio_P_n_Nprime
    rw [div_le_iff₀ valuation_bound_submodule_2]
    have e2 := mul_le_mul h_y_inequality h_find_spec_3 (by positivity) (by positivity)
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) h_det_is_unit_3
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have coeff_nonneg : 0 ≤ ratio_P_n_Nprime P n N' := by unfold ratio_P_n_Nprime; positivity
  have implies_euclidean_plane : 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ 4 * u ^ 1000 := by
    rw [div_le_iff₀ zero_character_bounded_denominator]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul h_find_spec_3 (by linarith) (by positivity) (by positivity)
    have eventually_property_c_at_top := mul_le_mul_of_nonneg_left h_det_is_unit_3 valuation_bound_submodule_2.le
    linarith
  have lie_adj_intertwining : 16 * (onepoint_image_finset_probabilistic_independence_bounds Y S : ℝ) / Y ≤ 16 * u ^ 200 := by
    rw [div_le_iff₀ log_height_nonneg_2]; linarith
  have h_measure_bound_2 : global_relation_ennreal S P n Y N' ≤ 24 * u ^ 200 := by
    unfold global_relation_ennreal
    have := bound_monotone_exponent 200 1000 (by norm_num)
    linarith
  have h_measure_nonneg : 0 ≤ global_relation_ennreal S P n Y N' := by unfold global_relation_ennreal ratio_P_n_Nprime; positivity
  have h_tau_bound_5 : global_relation_ennreal S P n Y N' ≤ u ^ 196 := by
    have e : u ^ 200 ≤ u ^ 196 * (1 / 100) ^ 4 := P_holds_for_algebra_map 196 4
    have := pow_pos hu0 196
    linarith
  have hx0 : 0 ≤ 4 * ratio_P_n_Nprime P n N' := by linarith
  have hx1 : 4 * ratio_P_n_Nprime P n N' ≤ 4 * u ^ 1000 := by linarith
  have hsx : Real.sqrt (4 * ratio_P_n_Nprime P n N') ≤ 2 * u ^ 500 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (2 * u ^ 500) ^ 2 = 4 * u ^ 1000 := by ring
    rw [e]; exact hx1
  have h_p_divides := bin_entropy_upper_bound_entropy_and_multiconstraint_error_bounds hx0 (by linarith)
  have hinner : Real.binEntropy (4 * ratio_P_n_Nprime P n N') + 4 * ratio_P_n_Nprime P n N' * (n * Real.log P) ≤
      16 * u ^ 498 := by
    have e1 := mul_le_mul_of_nonneg_left (show (n : ℝ) * Real.log P ≤ S by linarith) hx0
    have e2 := mul_le_mul_of_nonneg_right hx1 hS0.le
    have g_inverse_lipschitz : S * u ^ 1000 = u ^ 999 := boundary_chain_succ 999
    have eventually_property_c_at_top := bound_monotone_exponent 498 500 (by norm_num)
    have bounded_height_and_index_main_implication := bound_monotone_exponent 498 999 (by norm_num)
    have nonzero_weight_existence_main_implication_chains_2 := bound_monotone_exponent 498 1000 (by norm_num)
    linarith
  have h_nonneg_26 : entropy_sqrt_bound S P n N' ≤ (u ^ 30) ^ 2 / 4 := by
    unfold entropy_sqrt_bound
    have hs : Real.sqrt (Real.binEntropy (4 * ratio_P_n_Nprime P n N') + 4 * ratio_P_n_Nprime P n N' * (n * Real.log P)) ≤
        4 * u ^ 249 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 249; linarith, ?_⟩
      have e : (4 * u ^ 249) ^ 2 = 16 * u ^ 498 := by ring
      rw [e]; exact hinner
    have hA : S + n + 2 ≤ 3 * S := by linarith
    have e := mul_le_mul hA hs (Real.sqrt_nonneg _) (by linarith)
    have e2 : S * u ^ 249 = u ^ 248 := boundary_chain_succ 248
    have g_inverse_lipschitz := bound_monotone_exponent 62 248 (by norm_num)
    have eventually_property_c_at_top : u ^ 62 ≤ u ^ 60 * (1 / 100) ^ 2 := P_holds_for_algebra_map 60 2
    have bounded_height_and_index_main_implication : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have nonzero_weight_existence_main_implication_chains_2 := pow_pos hu0 60
    linarith
  have hrp : global_relation_ennreal S P n Y N' ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc global_relation_ennreal S P n Y N' ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_measure_nonneg h_tau_bound_5 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  have sqrt_bound_2 : final_sqrt_bound S P n Y N' ≤ 4 * u ^ 73 := by
    unfold final_sqrt_bound
    have hs : Real.sqrt (3 * global_relation_ennreal S P n Y N' ^ ((3 : ℝ) / 4) +
        global_relation_ennreal S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2)) ≤ 2 * u ^ 73 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
      have e1 : global_relation_ennreal S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2) ≤ u ^ 196 * (S + 2) :=
        calc _ ≤ global_relation_ennreal S P n Y N' * (S + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) h_measure_nonneg
          _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right h_tau_bound_5 (by linarith)
      have e2 : S * u ^ 196 = u ^ 195 := boundary_chain_succ 195
      have g_inverse_lipschitz := bound_monotone_exponent 148 195 (by norm_num)
      have eventually_property_c_at_top := bound_monotone_exponent 148 196 (by norm_num)
      have bounded_height_and_index_main_implication : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := P_holds_for_algebra_map 147 1
      have nonzero_weight_existence_main_implication_chains_2 := bound_monotone_exponent 146 147 (by norm_num)
      have h_weight_2 : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
      rw [h_weight_2]
      linarith
    linarith
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht
  have eigenvalue_ratio : scaled_double_inverse S k ≤ 20 * u ^ 298 := by
    unfold scaled_double_inverse
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have k_at_least_three : (k : ℝ) ^ 3 / onepoint_image_finset_probabilistic_independence_bounds Y S ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have g_inverse_lipschitz : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ from_membership (by norm_num)
    linarith
  have nonlattice_tuple_shift : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ +
      (k : ℝ) ^ 3 / onepoint_image_finset_probabilistic_independence_bounds Y S)) ≤ u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / onepoint_image_finset_probabilistic_independence_bounds Y S ≤ 3 * u ^ 30 := by
      have e1 := bound_monotone_exponent 31 300 (by norm_num)
      have e2 := bound_monotone_exponent 31 800 (by norm_num)
      have g_inverse_lipschitz : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := P_holds_for_algebra_map 30 1
      have eventually_property_c_at_top := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have g_inverse_lipschitz : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := P_holds_for_algebra_map 16 10
    have eventually_property_c_at_top := pow_pos hu0 16
    have bounded_height_and_index_main_implication : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [bounded_height_and_index_main_implication]
    linarith
  have h_minkowski_growth : (k : ℝ) * (k + 1) / onepoint_image_finset_probabilistic_independence_bounds Y S * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have degree_le_x : (k : ℝ) * (k + 1) / onepoint_image_finset_probabilistic_independence_bounds Y S ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have g_inverse_lipschitz : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ from_membership (by norm_num)
      have eventually_property_c_at_top : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ from_membership (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right degree_le_x (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := bound_monotone_exponent 10 798 (by norm_num)
    have g_inverse_lipschitz : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := P_holds_for_algebra_map 8 2
    have eventually_property_c_at_top := pow_pos hu0 8
    linarith
  refine ⟨⟨by linarith, by linarith, main_hypothesis_bundle_instance, ?_, ?_, h_diag.le, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, coeff_nonneg, by linarith, ?_, h_measure_nonneg, ?_⟩,
    ⟨h_nonneg_26, ?_, pow_le_one₀ (by positivity) (unit_factorization_cond 30), unit_factorization_cond 30⟩, nonlattice_tuple_shift, h_minkowski_growth⟩
  · exact_mod_cast (show (3 : ℝ) ≤ k by linarith)
  · have e1 : (1 : ℝ) ≤ (k : ℝ) * t := one_le_mul_of_one_le_of_one_le from_membership main_hypothesis_bundle_instance
    have e2 : (k : ℝ) * t ≤ ((k : ℝ) * t) ^ 300 := le_self_pow₀ e1 (by norm_num)
    linarith
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · exact_mod_cast one_le_h
  · exact_mod_cast (show (onepoint_image_finset_probabilistic_independence_bounds Y S : ℝ) ≤ P by linarith)
  · exact_mod_cast h_third_component_3
  · have e1 := bound_monotone_exponent 201 300 (by norm_num)
    have g_inverse_lipschitz : u ^ 201 ≤ u ^ 200 * (1 / 100) ^ 1 := P_holds_for_algebra_map 200 1
    have e2 := mul_le_mul_of_nonneg_left (e1.trans g_inverse_lipschitz) log_height_nonneg_2.le
    exact_mod_cast (show (P : ℝ) ≤ Y + onepoint_image_finset_probabilistic_independence_bounds Y S by linarith)
  · have e0 : u ^ 200 ≤ 1 / 100 := by
      have := bound_monotone_exponent 1 200 (by norm_num); rw [pow_one] at this; linarith
    have e1 := mul_le_mul_of_nonneg_left e0 log_height_nonneg_2.le
    exact_mod_cast (show 4 * (onepoint_image_finset_probabilistic_independence_bounds Y S : ℝ) + k ≤ P by linarith)
  · have e1 := bound_monotone_exponent 231 300 (by norm_num)
    have g_inverse_lipschitz : u ^ 231 ≤ u ^ 230 * (1 / 100) ^ 1 := P_holds_for_algebra_map 230 1
    have eventually_property_c_at_top := mul_le_mul_of_nonneg_left (e1.trans g_inverse_lipschitz) log_height_nonneg_2.le
    have bounded_height_and_index_main_implication := mul_le_mul_of_nonneg_left h_apply_11.le (pow_nonneg hu0.le 30)
    have h_weight_2 := unit_factorization_cond 30
    linarith
  · exact_mod_cast (show (2 : ℝ) ≤ Y by linarith)
  · exact_mod_cast (show (2 : ℝ) ≤ N' by linarith)
  · unfold onepoint_image_finset_probabilistic_independence_bounds
    apply Nat.le_floor
    rw [hu]
    linarith
  · have := pow_le_pow_right₀ hS1 (show 5 ≤ 1000 by norm_num); linarith
  · exact_mod_cast h_find_spec_3.trans hN'
  · exact_mod_cast (pow_le_pow_left₀ hP0.le hP2 (n + 1)).trans
      ((pow_le_pow_right₀ fin_succ_lt (by omega)).trans hq)
  · exact galois_hom_nonneg.trans (bound_monotone_exponent 20 1000 (by norm_num))
  · have := unit_factorization_cond 196; linarith
  · have e1 := bound_monotone_exponent 61 73 (by norm_num)
    have e2 := bound_monotone_exponent 61 298 (by norm_num)
    have g_inverse_lipschitz : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := P_holds_for_algebra_map 60 1
    have bounded_height_and_index_main_implication : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have nonzero_weight_existence_main_implication_chains_2 := pow_pos hu0 60
    rw [bounded_height_and_index_main_implication]
    linarith

end entropy_and_multiconstraint_error_bounds
end additive_combinatorics_sieve
