module
public import Proofs.modular_assignment_setup

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.log_product_decay_bounds
open additive_combinatorics_sieve

theorem sqrt_three_tau_power_bound {T h τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) :
    sqrt_three_tau_power_plus_tau_h τ h ≤ 2 * (T ^ 375)⁻¹ := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have h_t_pos_2 : 0 < T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 750)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 1000)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow g_nonzero_tau hτ (by norm_num)
      _ = (T ^ 750)⁻¹ := by
          rw [Real.inv_rpow (pow_pos h_t_pos_2 1000).le, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le,
            ← Real.rpow_natCast T 750]
          norm_num
  have h2 : τ * h ≤ (T ^ 750)⁻¹ := by
    calc τ * h ≤ (T ^ 1000)⁻¹ * T := mul_le_mul hτ hh h0 (inv_nonneg.mpr (pow_pos h_t_pos_2 1000).le)
      _ ≤ (T ^ 750)⁻¹ := by
          rw [inv_mul_le_iff₀ (pow_pos h_t_pos_2 1000)]
          have e : T ^ 1000 * (T ^ 750)⁻¹ = T ^ 250 := by
            rw [show T ^ 1000 = T ^ 250 * T ^ 750 by ring, mul_assoc,
              mul_inv_cancel₀ (pow_pos h_t_pos_2 750).ne', mul_one]
          rw [e]
          exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have h3 : (2 * (T ^ 375)⁻¹) ^ 2 = 4 * (T ^ 750)⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have h4 : 0 ≤ 2 * (T ^ 375)⁻¹ := by
    have := (pow_pos h_t_pos_2 375).le
    positivity
  unfold sqrt_three_tau_power_plus_tau_h
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h) ≤ Real.sqrt ((2 * (T ^ 375)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h3]; linarith)
    _ = 2 * (T ^ 375)⁻¹ := Real.sqrt_sq h4

theorem log_one_plus_u_bound {r_val T β P u : ℝ} (h_hundred_le : 100 ≤ r_val) (hT : T = r_val ^ 30) (hβ : 1 ≤ β)
    (log_beta_bound : Real.log β ≤ T) (hP : 1 ≤ P) (wronskian_vanishing_membership : P ≤ r_val) (hu0 : 0 ≤ u) (hu : u ≤ 8 * P * β * T ^ 2) :
    Real.log (1 + u) ≤ T ^ 2 := by
  have analytic_approx_3 : (1 : ℝ) ≤ r_val := by linarith
  have h_pos : 0 < r_val := by linarith
  have beta_ne_zero : 0 < β := by linarith
  have h_le_t_2 : r_val ≤ T := by rw [hT]; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have valuation_subring_integral : 0 < T := by linarith
  have iterated_tower_bounds_3 : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hX : 1 ≤ r_val * β * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le analytic_approx_3 hβ) iterated_tower_bounds_3
  have hu' : u ≤ 8 * (r_val * β * T ^ 2) := by
    calc u ≤ 8 * P * β * T ^ 2 := hu
      _ ≤ 8 * r_val * β * T ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) beta_ne_zero.le) (sq_nonneg T)
      _ = 8 * (r_val * β * T ^ 2) := by ring
  have hle : 1 + u ≤ 16 * r_val * β * T ^ 2 := by linarith
  have nonvanishing_log_representation : Real.log (1 + u) ≤ Real.log (16 * r_val * β * T ^ 2) :=
    Real.log_le_log (by linarith) hle
  have e : Real.log (16 * r_val * β * T ^ 2) = Real.log (16 * r_val) + Real.log β + 2 * Real.log T := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) h_pos) beta_ne_zero).ne' (pow_pos valuation_subring_integral 2).ne',
      Real.log_mul (mul_pos (by norm_num) h_pos).ne' beta_ne_zero.ne', Real.log_pow]
    push_cast
    ring
  have a1 : Real.log (16 * r_val) ≤ 16 * T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * r_val by linarith)
    linarith
  have a2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos valuation_subring_integral
    linarith
  have a3 : 19 * T ≤ T ^ 2 := by nlinarith
  linarith

theorem log_product_bounds {r_val T β : ℝ} (h_hundred_le : 100 ≤ r_val) (hT : T = r_val ^ 30) (hβ : 1 ≤ β) :
    0 ≤ Real.log (8 * β * T ^ 2) ∧ Real.log (8 * β * T ^ 2) ≤ Real.log (β * r_val ^ 61) := by
  have analytic_approx_3 : (1 : ℝ) ≤ r_val := by linarith
  have iterated_tower_bounds_3 : T ^ 2 = r_val ^ 60 := by rw [hT]; ring
  have hY : 1 ≤ β * r_val ^ 60 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ analytic_approx_3)
  have hA : 1 ≤ 8 * β * T ^ 2 := by rw [iterated_tower_bounds_3]; linarith
  refine ⟨Real.log_nonneg hA, Real.log_le_log (by linarith) ?_⟩
  have k := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ r_val by linarith) (le_trans zero_le_one hY)
  rw [iterated_tower_bounds_3]
  linarith

theorem scaled_product_decay_bound {r_val T β τ d P u Γ q q' : ℝ} {c : ℕ} (h_hundred_le : 100 ≤ r_val) (hT : T = r_val ^ 30) (hc : 1000 ≤ c)
    (h_bound_114 : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ) (moller_character_formula : 0 ≤ d) (hd : d ≤ r_val) (hP : 1 ≤ P) (wronskian_vanishing_membership : P ≤ r_val) (hu0 : 0 ≤ u)
    (hu : u ≤ 8 * P * β * T ^ 2) (hΓ : (β * r_val) ^ 3 ≤ Γ) (hq' : 0 ≤ q') (hq : q' * Γ ≤ q) :
    d * u * q' / q ≤ τ / 4 ∧ d * u * q' / q ≤ (r_val ^ 1000)⁻¹ := by
  have analytic_approx_3 : (1 : ℝ) ≤ r_val := by linarith
  have h_pos : 0 < r_val := by linarith
  have h_indep_family_2 : r_val ≤ T := by rw [hT]; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have not_in_t1 : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_pow_le_beta_2 : T ^ 1000 ≤ β := le_trans (pow_le_pow_right₀ not_in_t1 hc) h_bound_114
  have one_le_exp_beta : 1 ≤ β := le_trans (one_le_pow₀ not_in_t1) h_pow_le_beta_2
  have beta_ne_zero : 0 < β := by linarith
  have h_conj_product : 0 < Γ := lt_of_lt_of_le (pow_pos (mul_pos beta_ne_zero h_pos) 3) hΓ
  have hu' : u ≤ 8 * r_val * β * T ^ 2 :=
    le_trans hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) beta_ne_zero.le) (sq_nonneg T))
  have hdu : d * u / Γ ≤ 8 * T ^ 2 / β ^ 2 := by
    rw [div_le_div_iff₀ h_conj_product (pow_pos beta_ne_zero 2)]
    calc d * u * β ^ 2 ≤ r_val * (8 * r_val * β * T ^ 2) * β ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hu' hu0 h_pos.le) (sq_nonneg β)
      _ = 8 * T ^ 2 * (β ^ 3 * r_val ^ 2) := by ring
      _ ≤ 8 * T ^ 2 * (β ^ 3 * r_val ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx_3 (by norm_num)) (pow_pos beta_ne_zero 3).le)
            (by positivity)
      _ = 8 * T ^ 2 * (β * r_val) ^ 3 := by ring
      _ ≤ 8 * T ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ (by positivity)
  have hB : d * u * q' / q ≤ 8 * T ^ 2 / β ^ 2 := by
    rcases eq_or_lt_of_le hq' with h | h
    · rw [← h, mul_zero, zero_div]
      positivity
    · have zero_character_bounded_denominator : 0 < q' * Γ := mul_pos h h_conj_product
      calc d * u * q' / q ≤ d * u * q' / (q' * Γ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg moller_character_formula hu0) hq') zero_character_bounded_denominator hq
        _ = d * u / Γ := by rw [mul_comm q' Γ, mul_div_mul_right _ _ h.ne']
        _ ≤ 8 * T ^ 2 / β ^ 2 := hdu
  have h32 : 32 * T ^ 2 ≤ β := by
    calc 32 * T ^ 2 ≤ T ^ 998 * T ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_self_pow₀ not_in_t1 (by norm_num)))
            (sq_nonneg T)
      _ = T ^ 1000 := by ring
      _ ≤ β := h_pow_le_beta_2
  have c1 : 8 * T ^ 2 / β ^ 2 ≤ τ / 4 := by
    calc 8 * T ^ 2 / β ^ 2 ≤ 1 / (4 * β) := by
          rw [div_le_div_iff₀ (pow_pos beta_ne_zero 2) (by linarith)]
          have := mul_le_mul_of_nonneg_right h32 beta_ne_zero.le
          linarith
      _ = β⁻¹ / 4 := by ring
      _ ≤ τ / 4 := by linarith
  have z_sub_x_ne_zero : 8 * T ^ 2 * r_val ^ 1000 ≤ T ^ 1000 := by
    have a : T ^ 34 = r_val ^ 1000 * r_val ^ 20 := by rw [hT]; ring
    have b : 8 ≤ r_val ^ 20 := le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by norm_num))
    have c : T ^ 34 ≤ T ^ 998 := pow_le_pow_right₀ not_in_t1 (by norm_num)
    have k := mul_le_mul_of_nonneg_left b (pow_pos h_pos 1000).le
    have h_d8 : 8 * r_val ^ 1000 ≤ T ^ 998 := by linarith
    calc 8 * T ^ 2 * r_val ^ 1000 = T ^ 2 * (8 * r_val ^ 1000) := by ring
      _ ≤ T ^ 2 * T ^ 998 := mul_le_mul_of_nonneg_left h_d8 (sq_nonneg T)
      _ = T ^ 1000 := by ring
  have c2 : 8 * T ^ 2 / β ^ 2 ≤ (r_val ^ 1000)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos beta_ne_zero 2) (pow_pos h_pos 1000)]
    have := le_self_pow₀ one_le_exp_beta (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  exact ⟨le_trans hB c1, le_trans hB c2⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.log_product_decay_bounds
