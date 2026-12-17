module
public import Proofs.sieve_weighted_measure
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

noncomputable section

namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution.parameter_growth_inequality_chain

open additive_combinatorics_sieve

theorem parameter_inequality_chain_parameter_growth_inequality_chain {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {c : ℕ} (hc : 2000 ≤ c) {Θ : ℝ} (hΘ : 1 ≤ Θ)
    {r m : ℕ} (h_m_le_n_3 : m ≤ r) {q q' N₁ : ℕ} [NeZero q] [NeZero q'] [NeZero N₁]
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') (hq : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (h_log_inverse_eq : Real.log q ^ c ≤ sc.T) :
    (q' : ℝ) ≤ q ∧ 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q ∧
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      1 ≤ Real.log q ∧ ∀ c' : ℕ, c' ≤ c → Real.log q ^ c' ≤ sc.T := by
  have h_t_lower_bound : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  generalize sc.T = T at h_t_lower_bound hq h_log_inverse_eq ⊢
  have t_plus_s1_ne : (10 : ℝ) ≤ T :=
    ((pow_one (10 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans h_t_lower_bound
  have h2 : (2 : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by
    have blocks_eq : (2 : ℝ) ^ 2000 ≤ T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 2000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 2000 ≤ 5000))).trans h_t_lower_bound
    calc (2 : ℝ) = ((2 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) blocks_eq (by positivity)
      _ = T ^ (1 / 2000 : ℝ) := by norm_num
  clear h_t_lower_bound
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) t_plus_s1_ne
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_radius : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hN1 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have h_card_bound_38 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have h_cd_positive : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ analytic_approx
  have hfac : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_card_bound_38 hr1) h_cd_positive
  have approximation_bound_4 : (q' : ℝ) ≤ q := by
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * T ^ 10) := mul_le_mul_of_nonneg_left hfac (by linarith)
      _ = q' * 3 ^ r * (r + 1) * T ^ 10 := by ring
      _ ≤ q := hq
  have h_witness_7 : T ^ 10 ≤ (q : ℝ) := by
    calc T ^ 10 = 1 * T ^ 10 := (one_mul _).symm
      _ ≤ (q' * 3 ^ r * ((r : ℝ) + 1)) * T ^ 10 :=
          mul_le_mul_of_nonneg_right
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_radius h_card_bound_38) hr1)
            (by linarith)
      _ ≤ q := hq
  have h_t_le_q : T ≤ (q : ℝ) := (le_self_pow₀ analytic_approx (by norm_num)).trans h_witness_7
  have h_log_nonneg_26 : 1 ≤ Real.log q := by
    have he : Real.exp 1 ≤ (q : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) he
  have house_pow_le_pow_house : ∀ c' : ℕ, c' ≤ c → Real.log q ^ c' ≤ T := fun c' hc' =>
    (pow_le_pow_right₀ h_log_nonneg_26 hc').trans h_log_inverse_eq
  have hc0 : c ≠ 0 := by omega
  have hlq : Real.log q ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log q ≤ T ^ ((c : ℝ)⁻¹) := by
      calc Real.log q = (Real.log q ^ c) ^ ((c : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ T ^ ((c : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg (by linarith) _) h_log_inverse_eq (by positivity)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx ?_)
    rw [one_div]
    apply inv_anti₀ (by norm_num : (0 : ℝ) < 2000)
    exact_mod_cast hc
  have hsplit : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  have h_l_eq_q : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) approximation_bound_4
  have hsum : Real.log q + Real.log q' ≤ T ^ (1 / 1000 : ℝ) := by
    rw [hsplit]
    nlinarith
  have n_theta_pow_le_q : (N₁ : ℝ) ≤ q' := by
    have h_third_3 : (1 : ℝ) ≤ Θ ^ ((c : ℝ) * Θ) :=
      Real.one_le_rpow hΘ (mul_nonneg (Nat.cast_nonneg c) (by linarith))
    calc (N₁ : ℝ) = N₁ * 1 := (mul_one _).symm
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left h_third_3 (by linarith)
      _ ≤ q' := hq'
  have log_nonneg_11 : 0 ≤ Real.log q' := Real.log_nonneg h_radius
  have h_mem_cast : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (n_theta_pow_le_q.trans approximation_bound_4)
  have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_m_le_n_3
  have hm : (m : ℝ) + 1 ≤ r + 1 := by
    have : (m : ℝ) ≤ r := by exact_mod_cast h_m_le_n_3
    linarith
  refine ⟨approximation_bound_4, ?_, hsum, by linarith, h_log_nonneg_26, house_pow_le_pow_house⟩
  calc 3 ^ m * ((m : ℝ) + 1) * q' * T ^ 10 = (3 ^ m * ((m : ℝ) + 1)) * (q' * T ^ 10) := by ring
    _ ≤ (3 ^ r * ((r : ℝ) + 1)) * (q' * T ^ 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h3 hm (by positivity) (by positivity))
          (mul_nonneg (by linarith) (by linarith))
    _ = q' * 3 ^ r * (r + 1) * T ^ 10 := by ring
    _ ≤ q := hq

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution.parameter_growth_inequality_chain

end
