module

public import Proofs.sieve_predicate_ops
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.power_sieve_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

private lemma power_inequality_large_base {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hab : b + 1 / 1000 ≤ a) :
    T ^ (-a) ≤ T ^ (-b) / 10 ^ 5 := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have h_det_norm_lower_bound : (10 : ℝ) ^ 5 ≤ T ^ (a - b) := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) ^ 5 = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by linarith)
  have hsplit : T ^ (-a) = T ^ (-b) * (T ^ (a - b))⁻¹ := by
    rw [← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]
    ring_nf
  rw [hsplit, div_eq_mul_inv]
  gcongr

theorem sum_of_ratios_bound {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {M P : ℕ} (hM : 1 ≤ M) (hP : 2 * P ≤ M)
    (h_le_submodule : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {t : ℝ≥0} (ht : sc.T ^ 10 ≤ (t : ℝ)) {δ o' x : ℝ} (ho' : 0 ≤ o')
    (hx : 0 ≤ x) :
    (δ * Real.sqrt M + zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt M + 20 * max o' (M * sc.e) + 100 / t +
        2 * (Real.sqrt P * (x / 2 + o₁ sc + 30 / t) + M * (zmod_equidistribution_main.sieve_decay_power sc 1 + 30 / t)) +
        zmod_equidistribution_main.sieve_decay_power sc 3 * Real.sqrt M + 10 / t) / Real.sqrt M + 2 * zmod_equidistribution_main.sieve_decay_power sc 1 ≤
      δ + 100 * o' + 2 * o₁ sc + 100 / t + x := by
  obtain ⟨field_descent_to_polynomial, -, he⟩ := hT
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) field_descent_to_polynomial
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  set o := o₁ sc with h_defn_eq
  set s := Real.sqrt (M : ℝ) with h_sigma_over_sqrt_m
  set p := Real.sqrt (P : ℝ) with poly_map_exists
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : 1 ≤ s := by rw [h_sigma_over_sqrt_m]; exact Real.one_le_sqrt.mpr hM1
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hss : s * s = M := Real.mul_self_sqrt (by positivity)
  have hpp : p * p = P := Real.mul_self_sqrt (by positivity)
  have eq_inv_right : 2 * (P : ℝ) ≤ M := by exact_mod_cast hP
  have b_mem_m : s ≤ M := by nlinarith
  have hp2 : 2 * p ≤ 1.42 * s := by nlinarith
  have hps : p ≤ s := by linarith
  have h_o_nonneg : 0 < o := by rw [h_defn_eq, o₁, zmod_equidistribution_main.sieve_decay_power]; exact Real.rpow_pos_of_pos valuation_subring_integral _
  have t_plus_s1_ne : (0 : ℝ) < sc.T ^ 10 := by positivity
  have height_of_finite_family_nonneg : (0 : ℝ) < t := lt_of_lt_of_le t_plus_s1_ne ht
  have ho : o = sc.T ^ (-(1 / 243 : ℝ)) := by rw [h_defn_eq, o₁, zmod_equidistribution_main.sieve_decay_power]; norm_num
  have fourier_parity : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [zmod_equidistribution_main.sieve_decay_power]; norm_num
  have implies_euclidean_plane : zmod_equidistribution_main.sieve_decay_power sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [zmod_equidistribution_main.sieve_decay_power]; norm_num
  have lie_adj_intertwining : zmod_equidistribution_main.sieve_decay_power sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [zmod_equidistribution_main.sieve_decay_power]; norm_num
  have ceiling_quotient_formula : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ o / 10 ^ 5 := by rw [fourier_parity, ho]; exact power_inequality_large_base field_descent_to_polynomial (by norm_num)
  have degree_formula_local_embedding_approximation : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ o / 10 ^ 5 := by rw [implies_euclidean_plane, ho]; exact power_inequality_large_base field_descent_to_polynomial (by norm_num)
  have unit_shift_lemma : zmod_equidistribution_main.sieve_decay_power sc 3 ≤ o / 10 ^ 5 := by rw [lie_adj_intertwining, ho]; exact power_inequality_large_base field_descent_to_polynomial (by norm_num)
  have fractional_tail_bound : M * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
          rw [fourier_parity]; gcongr
      _ = sc.T ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add valuation_subring_integral]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact power_inequality_large_base field_descent_to_polynomial (by norm_num)
  have m_sc_e_bound : M * sc.e ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) :=
          (mul_le_mul_of_nonneg_left he (by positivity)).trans
            (mul_le_mul_of_nonneg_right h_le_submodule (Real.rpow_nonneg valuation_subring_integral.le _))
      _ = sc.T ^ (-(20 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add valuation_subring_integral]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact power_inequality_large_base field_descent_to_polynomial (by norm_num)
  have ratio_upper_bound : M / (t : ℝ) ≤ o / 10 ^ 5 := by
    have hti : (1 : ℝ) / t ≤ sc.T ^ (-(10 : ℝ)) := by
      have eval_sum_result : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
      rw [Real.rpow_neg valuation_subring_integral.le, eval_sum_result, one_div]
      exact inv_anti₀ t_plus_s1_ne ht
    calc (M : ℝ) / t = M * (1 / t) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(10 : ℝ)) := by gcongr
      _ = sc.T ^ (-(10 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add valuation_subring_integral]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact power_inequality_large_base field_descent_to_polynomial (by norm_num)
  have hu : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr height_of_finite_family_nonneg.le
  have h_ratio_bound_14 : (M : ℝ) * (t : ℝ)⁻¹ ≤ o / 10 ^ 5 := by rw [← div_eq_mul_inv]; exact ratio_upper_bound
  have f1 : (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hM1
  have f2 : p * (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hps.trans b_mem_m) hu
  have swap_first_second_components : (t : ℝ)⁻¹ ≤ s * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hs1
  have pair_four_eq_and : p * x ≤ s * x := mul_le_mul_of_nonneg_right hps hx
  have pair_five_eq_ex : 2 * p * o ≤ 1.42 * s * o := mul_le_mul_of_nonneg_right hp2 h_o_nonneg.le
  have G_property_6 : o ≤ s * o := le_mul_of_one_le_left h_o_nonneg.le hs1
  have G_property_7 : o' ≤ s * o' := le_mul_of_one_le_left ho' hs1
  have g_satisfies_property_8 : 0 ≤ s * o' := mul_nonneg hs0.le ho'
  have g1 : zmod_equidistribution_main.sieve_decay_power sc 1 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right ceiling_quotient_formula hs0.le
  have g2 : zmod_equidistribution_main.sieve_decay_power sc 2 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation hs0.le
  have eta2_over_eta3_cubed : zmod_equidistribution_main.sieve_decay_power sc 3 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right unit_shift_lemma hs0.le
  have hmax : max o' (M * sc.e) ≤ o' + o / 10 ^ 5 :=
    max_le (by linarith [h_o_nonneg]) (by linarith [m_sc_e_bound])
  rw [div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at fractional_tail_bound g1 g2 eta2_over_eta3_cubed hmax
  linarith [fractional_tail_bound, g1, g2, eta2_over_eta3_cubed, hmax, f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, G_property_6, G_property_7, g_satisfies_property_8, h_ratio_bound_14]

end spectral_character_approximation.canonical_submodule_pair.power_sieve_inequalities
