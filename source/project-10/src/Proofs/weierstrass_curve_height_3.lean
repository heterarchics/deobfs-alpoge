module
public import Proofs.l_function_height_bounds_2
import Proofs.eisenstein_zeta_relations
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace valuation_height_bounds_4

open Real CongruenceSubgroup

private lemma conductor_at_least_one (W : WeierstrassCurve ℤ) : 1 ≤ curve_radical_bound W := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  split_ifs
  · exact pow_ne_zero 2 hp0
  · exact hp0

private lemma log_1728_at_most_8 : log 1728 ≤ 8 := by
  have h2 := log_two_lt_d9
  have h : log 1728 ≤ log ((2 : ℝ) ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  push_cast at h
  linarith

private lemma height_inequality_m_le_1728n {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M ≤ 1728 * N) :
    (M : ℝ) * (1 + log M) ^ 6 ≤ 1728 * N * (9 + log N) ^ 6 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have m_bound : (M : ℝ) ≤ 1728 * N := by exact_mod_cast hMN
  have h_log_nonneg_2 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have log_bound_2 : 0 ≤ log (N : ℝ) := log_nonneg hN'
  have nonvanishing_log_representation : log (M : ℝ) ≤ log 1728 + log N := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) m_bound
  have z_sub_x_ne_zero := log_1728_at_most_8
  have hbase : 1 + log (M : ℝ) ≤ 9 + log N := by linarith
  have house_pow_le_pow_house : (1 + log (M : ℝ)) ^ 6 ≤ (9 + log N) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hbase 6
  calc (M : ℝ) * (1 + log M) ^ 6 ≤ (1728 * N) * (9 + log N) ^ 6 :=
        mul_le_mul m_bound house_pow_le_pow_house (by positivity) (by positivity)
    _ = 1728 * N * (9 + log N) ^ 6 := by ring

private lemma real_pow_sixth_root_identity_valuation_height_bounds_5_3 {S : ℝ} (hS : 0 ≤ S) :
    S ^ (1 / 6 : ℝ) = (S ^ (1 / 12 : ℝ)) ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hS]
  norm_num

theorem main_result_42 (hD : l_function_denominator_bound_valuation_height_bounds_5_2) (hS : height_power_bound_valuation_height_bounds_5) : conditional_l_function_bound := by
  intro h_intro_epsilon ε K hε h_frac_lt_five hK logHeight_nat_bound W hΔ exists_orthogonal_nilpotent_element
  obtain ⟨M, f, _, hM, hdvd, hq, _, _⟩ := h_intro_epsilon W hΔ
  have disc_ne_zero_2 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨L, hL⟩ := existence_of_period_pair_valuation_height_bounds_5_4 _ disc_ne_zero_2
  have h_sequence_prop : elliptic_cusp_form_setup W L f := ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hq⟩
  obtain ⟨c, D, hc, hper, total_coeff_degree, h_obtain_mid⟩ := hD W L M f h_sequence_prop
  refine ⟨L, M, f, c, D, h_sequence_prop, hdvd, hc, hper, total_coeff_degree, ?_⟩
  set N := curve_radical_bound W
  have hN : 1 ≤ N := conductor_at_least_one W
  have hMN : M ≤ 1728 * N := Nat.le_of_dvd (by positivity) hdvd
  have h_pos_zero_two := height_inequality_m_le_1728n hM hN hMN
  set S := curve_invariant_max_norm (W.map (Int.castRingHom ℂ))
  have hS0 : 0 ≤ S := le_trans (by positivity) (le_max_left _ _)
  have bounded_integral_power_and_root := hS ε K hε h_frac_lt_five hK logHeight_nat_bound W hΔ exists_orthogonal_nilpotent_element
  have hr0 : 0 ≤ S ^ (1 / 12 : ℝ) := rpow_nonneg hS0 _
  have hsize : S ^ (1 / 6 : ℝ) ≤ height_bound_expression_valuation_height_bounds_5 ε K N ^ 2 := by
    rw [real_pow_sixth_root_identity_valuation_height_bounds_5_3 hS0]
    exact pow_le_pow_left₀ hr0 bounded_integral_power_and_root 2
  calc (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := h_obtain_mid
    _ = 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6) * S ^ (1 / 6 : ℝ) := by ring
    _ ≤ 10 ^ 14 * (1728 * N * (9 + log N) ^ 6) * height_bound_expression_valuation_height_bounds_5 ε K N ^ 2 := by
        gcongr
    _ ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * height_bound_expression_valuation_height_bounds_5 ε K N ^ 2 := by
        have : 0 ≤ (N : ℝ) * (9 + log N) ^ 6 * height_bound_expression_valuation_height_bounds_5 ε K N ^ 2 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have : 0 ≤ log (N : ℝ) := log_nonneg this
          positivity
        nlinarith

end valuation_height_bounds_4
