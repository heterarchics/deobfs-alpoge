module
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure

open additive_combinatorics_sieve

theorem asymptotic_decay_bound (A : ℕ) : ∃ c : ℕ, ∀ (sc : sieve_parameter_context) (ce : ℕ), 2 ≤ ce → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
    Θ ^ (-((A + 1 : ℕ) : ℝ)) + ((10 * r : ℝ≥0) : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 4 * √((r + 1 : ℕ) : ℝ)) +
        ((r : ℝ≥0) : ℝ) * ((1 + ((10 : ℝ≥0) : ℝ)) * (10 * √(sc.e * sc.T * ((r + 1 : ℕ) : ℝ)))) ≤
      Θ ^ (-(A : ℝ)) := by
  refine ⟨81 * (A + 4), ?_⟩
  intro sc ce hce he Θ r r_le_theta hΘ h_scaled_bound_le_threshold
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast]
  have hy1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) = (Θ ^ (A + 1))⁻¹ := by rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast]
  have hc1 : ((10 * r : ℝ≥0) : ℝ) = 10 * r := by push_cast; ring
  have norm_inv_two_complex_le_one : ((r : ℝ≥0) : ℝ) = r := by simp
  have hc3 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  have h_c_sq_bound : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
  rw [hy, hy1, hc1, norm_inv_two_complex_le_one, hc3, h_c_sq_bound]
  set Q := (Θ ^ A)⁻¹ with hQ
  have h_log_height_nonneg_2 : 0 < Q := inv_pos.2 (pow_pos h_cast_nonneg_4 A)
  have h_fourth_chosen : (0 : ℝ) < Θ ^ 4 := pow_pos h_cast_nonneg_4 4
  set u := (Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 h_fourth_chosen
  have hensel_iteration_witness : Θ * Θ * u ≤ 1 / 10000 := by
    have h4 : Θ * Θ * u = (Θ ^ 2)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have h_theta_u_le : Θ * u ≤ 1 / 1000000 := by
    have h4 : Θ * u = (Θ ^ 3)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (1000000 : ℝ) ≤ Θ ^ 3 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have t1 : (Θ ^ (A + 1))⁻¹ ≤ Q / 100 := by
    rw [pow_succ, mul_inv, hQ]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ h_cast_nonneg_4 (by norm_num)]; simpa using hΘ
    have hQ' := h_log_height_nonneg_2.le
    rw [hQ] at hQ'
    nlinarith
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ Q * u := by
    have h_continuous_3 : Θ ^ (81 * (A + 4)) ≤ sc.T := h_scaled_bound_le_threshold
    unfold zmod_equidistribution_main.sieve_decay_power
    have exp8_lower_bound : -((1 / 3 : ℝ) ^ 4) = -(1 / 81 : ℝ) := by norm_num
    rw [exp8_lower_bound]
    calc sc.T ^ (-(1 / 81 : ℝ)) ≤ (Θ ^ (81 * (A + 4))) ^ (-(1 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos h_cast_nonneg_4 _) h_continuous_3 (by norm_num)
      _ = (Θ ^ (A + 4))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le, ← Real.rpow_natCast, ← Real.rpow_neg h_cast_nonneg_4.le]
          congr 1
          push_cast
          ring
      _ = Q * u := by rw [pow_add, mul_inv]
  have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := Real.rpow_nonneg valuation_subring_integral.le _
  have term_vyzblb : √((r : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left h_cast_nonneg_4.le]
    nlinarith
  have hs1 : 0 ≤ √((r : ℝ) + 1) := Real.sqrt_nonneg _
  have t2 : 10 * (r : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 4 * √((r : ℝ) + 1)) ≤ Q / 1000 := by
    have h := mul_le_mul h_sum_bound_3 term_vyzblb hs1 (mul_nonneg h_log_height_nonneg_2.le hu0.le)
    have h' : 10 * (r : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 4 * √((r : ℝ) + 1)) ≤ 10 * Θ * (Q * u * Θ) :=
      mul_le_mul (by linarith) h (mul_nonneg h_kronecker hs1) (by linarith)
    have h'' : 10 * Θ * (Q * u * Θ) = 10 * Q * (Θ * Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left hensel_iteration_witness (by linarith : (0 : ℝ) ≤ 10 * Q)
    linarith
  have h_ramification_tower : sc.e * sc.T ≤ sc.T⁻¹ := by
    have h2 : sc.T ^ 2 ≤ sc.T ^ ce := pow_le_pow_right₀ analytic_approx hce
    rw [he, inv_mul_le_iff₀ (pow_pos valuation_subring_integral ce)]
    calc sc.T = sc.T ^ 2 * sc.T⁻¹ := by rw [sq, mul_assoc, mul_inv_cancel₀ valuation_subring_integral.ne', mul_one]
      _ ≤ sc.T ^ ce * sc.T⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 valuation_subring_integral.le)
  have t_inv_span_singleton : sc.T⁻¹ ≤ (Θ ^ (2 * A + 10))⁻¹ := by
    have h1 : Θ ^ (2 * A + 10) ≤ Θ ^ (81 * (A + 4)) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
    exact inv_anti₀ (pow_pos h_cast_nonneg_4 _) (h1.trans h_scaled_bound_le_threshold)
  have pfaffian_as_determinant_of_submatrix : √(sc.e * sc.T * ((r : ℝ) + 1)) ≤ Q * u := by
    rw [Real.sqrt_le_left (mul_nonneg h_log_height_nonneg_2.le hu0.le)]
    have norm_inv_two_real_le_one : (r : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
    have h_ratio_nonneg_3 : 0 ≤ sc.e * sc.T := mul_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le
    calc sc.e * sc.T * ((r : ℝ) + 1) ≤ (Θ ^ (2 * A + 10))⁻¹ * Θ ^ 2 :=
          mul_le_mul (h_ramification_tower.trans t_inv_span_singleton) norm_inv_two_real_le_one (by linarith) (inv_nonneg.2 (pow_pos h_cast_nonneg_4 _).le)
      _ = (Q * u) ^ 2 := by
          rw [hQ, hu]
          field_simp
          ring
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Q / 1000 := by
    have hs0 : 0 ≤ √(sc.e * sc.T * ((r : ℝ) + 1)) := Real.sqrt_nonneg _
    have h' : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Θ * (110 * (Q * u)) := by
      have := mul_le_mul_of_nonneg_left pfaffian_as_determinant_of_submatrix (by norm_num : (0 : ℝ) ≤ 110)
      exact mul_le_mul r_le_theta (by linarith) (by positivity) (by linarith)
    have h'' : Θ * (110 * (Q * u)) = 110 * Q * (Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left h_theta_u_le (by linarith : (0 : ℝ) ≤ 110 * Q)
    linarith
  linarith

end spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure
