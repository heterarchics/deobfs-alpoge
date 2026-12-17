import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private def is_prime_pow_candidate (k : ℕ) : Bool :=
  decide (2 ≤ k) && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].all
    (fun p => !(k % p == 0) || (List.range 12).any (fun e => p ^ e == k))

private lemma prime_pow_passes_filter (k : ℕ) (hk : k ≤ 3000) (h : IsPrimePow k) :
    is_prime_pow_candidate k = true := by
  have h2 := h.two_le
  obtain ⟨q, e, hq, he, rfl⟩ := (isPrimePow_nat_iff _).1 h
  have key : ∀ p : ℕ, p.Prime → q ^ e % p = 0 → ∃ f, f < 12 ∧ p ^ f = q ^ e := by
    intro p hp hd
    have hd' : p ∣ q ^ e := Nat.dvd_of_mod_eq_zero hd
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hd')
    subst hpq
    refine ⟨e, ?_, rfl⟩
    by_contra hlt
    have h12 : 12 ≤ e := by omega
    have h1 : 2 ^ 12 ≤ p ^ e :=
      le_trans (Nat.pow_le_pow_left hp.two_le 12) (Nat.pow_le_pow_right hp.pos h12)
    have h3 := h1.trans hk
    norm_num at h3
  have cubic_diophantine_bound_for_helper_fn : ∀ p ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53],
      (!(q ^ e % p == 0) || (List.range 12).any (fun f => p ^ f == q ^ e)) = true := by
    intro p hp
    have hpp : p.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> norm_num
    by_cases hd : q ^ e % p = 0
    · obtain ⟨f, hf, hpf⟩ := key p hpp hd
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
      exact Or.inr ⟨f, hf, hpf⟩
    · simp [hd]
  simp only [is_prime_pow_candidate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨h2, cubic_diophantine_bound_for_helper_fn⟩

private lemma log_three_at_least_one_zeta_zero_counting_bounds : (1 : ℝ) ≤ Real.log 3 := by
  have := Real.log_le_log (Real.exp_pos 1)
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
  rwa [Real.log_exp] at this

private lemma log_lower_bound_2a3b (M : ℝ) (a b : ℕ) (hab : (2 : ℝ) ^ a * 3 ^ b ≤ M) :
    (a : ℝ) * 0.6931471803 + b ≤ Real.log M := by
  have choice_q_H_pi_bound := Real.log_two_gt_d9
  have m_divisible_by_three := log_three_at_least_one_zeta_zero_counting_bounds
  have hpos : (0 : ℝ) < 2 ^ a * 3 ^ b := by positivity
  have nonvanishing_log_representation : Real.log ((2 : ℝ) ^ a * 3 ^ b) = a * Real.log 2 + b * Real.log 3 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h1 := Real.log_le_log hpos hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) ≤ b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left choice_q_H_pi_bound.le ha, mul_le_mul_of_nonneg_left m_divisible_by_three hb]

private lemma prime_pow_counting_bound (x M : ℝ) (B c a b : ℕ) (r : ℝ) (hB : B ≤ 3000)
    (hxB : x < (B : ℝ) + 1) (h_eval_eq_zero : M ≤ x) (hab : (2 : ℝ) ^ a * 3 ^ b ≤ M) (hr0 : 0 ≤ r)
    (hr : r ^ 2 ≤ M)
    (h_factorization_13 : ((Finset.range (B + 1)).filter (fun k => is_prime_pow_candidate k = true)).card ≤ c)
    (hc : (c : ℝ) ≤ 3 / 2 * r * ((a : ℝ) * 0.6931471803 + b)) :
    (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤ 3 / 2 * √x * Real.log x := by
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hab
  have hL := log_lower_bound_2a3b M a b hab
  have l_pos : (0 : ℝ) ≤ (a : ℝ) * 0.6931471803 + b := by positivity
  have hx0 : 0 ≤ x := hM.le.trans h_eval_eq_zero
  have hfl : ⌊x⌋₊ ≤ B := by
    have : ⌊x⌋₊ < B + 1 := (Nat.floor_lt hx0).2 (by exact_mod_cast hxB)
    omega
  have hsub : (Finset.Iic ⌊x⌋₊).filter IsPrimePow ⊆
      (Finset.range (B + 1)).filter (fun k => is_prime_pow_candidate k = true) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range] at hk ⊢
    exact ⟨by omega, prime_pow_passes_filter k (by omega) hk.2⟩
  have h1 : (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤ c := by
    exact_mod_cast (Finset.card_le_card hsub).trans h_factorization_13
  have hrs : r ≤ √x := by
    have := Real.sqrt_le_sqrt (hr.trans h_eval_eq_zero)
    rwa [Real.sqrt_sq hr0] at this
  have h_lower_endpoint_bound := hL.trans (Real.log_le_log hM h_eval_eq_zero)
  calc (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤ c := h1
    _ ≤ 3 / 2 * r * ((a : ℝ) * 0.6931471803 + b) := hc
    _ ≤ 3 / 2 * √x * Real.log x := by
      apply mul_le_mul (by linarith) h_lower_endpoint_bound l_pos (by positivity)

theorem prime_pow_count_upper_bound (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ 3000) :
    (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤ 3 / 2 * √x * Real.log x := by
  rcases lt_or_ge x 3 with h3 | h3
  · exact prime_pow_counting_bound x 2 2 1 1 0 1.41 (by norm_num) (by push_cast; linarith) hx
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 4 with h4 | h4
  · exact prime_pow_counting_bound x 3 3 2 0 1 1.73 (by norm_num) (by push_cast; linarith) h3
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 7 with h7 | h7
  · exact prime_pow_counting_bound x 4 6 4 2 0 2 (by norm_num) (by push_cast; linarith) h4
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 9 with h_sub_ne_zero | h_sub_ne_zero
  · exact prime_pow_counting_bound x 7 8 6 1 1 2.64 (by norm_num) (by push_cast; linarith) h7
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 16 with pow_k_eq_16 | pow_k_eq_16
  · exact prime_pow_counting_bound x 9 15 9 3 0 3 (by norm_num) (by push_cast; linarith) h_sub_ne_zero
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 31 with h31 | h31
  · exact prime_pow_counting_bound x 16 30 16 4 0 4 (by norm_num) (by push_cast; linarith) pow_k_eq_16
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 61 with h_q_pow_le_t_2 | h_q_pow_le_t_2
  · exact prime_pow_counting_bound x 31 60 25 3 1 5.56 (by norm_num) (by push_cast; linarith) h31
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 131 with h_counting | h_counting
  · exact prime_pow_counting_bound x 61 130 44 4 1 7.81 (by norm_num) (by push_cast; linarith) h_q_pow_le_t_2
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 331 with h_34 | h_34
  · exact prime_pow_counting_bound x 131 330 83 7 0 11.44 (by norm_num) (by push_cast; linarith) h_counting
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 729 with pow_theta_le_t | pow_theta_le_t
  · exact prime_pow_counting_bound x 331 728 151 8 0 18.19 (by norm_num) (by push_cast; linarith) h_34
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 1427 with x_lt_or_ge_1427 | x_lt_or_ge_1427
  · exact prime_pow_counting_bound x 729 1426 252 9 0 27 (by norm_num) (by push_cast; linarith) pow_theta_le_t
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  rcases lt_or_ge x 2411 with h_lt_or_ge_2411 | h_lt_or_ge_2411
  · exact prime_pow_counting_bound x 1427 2410 392 10 0 37.77 (by norm_num) (by push_cast; linarith)
      x_lt_or_ge_1427 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  exact prime_pow_counting_bound x 2411 3000 466 11 0 49.1 (by norm_num) (by push_cast; linarith)
    h_lt_or_ge_2411 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

private lemma sqrt_log_quadratic_bound (t : ℝ) (ht : 3 ≤ t) (ht' : t ≤ 3000) :
    √t ≤ Real.log t * (3 / 4 * Real.log t + 3 / 2) := by
  have choice_q_H_pi_bound := Real.log_two_gt_d9
  have span_power : ∀ a b ρ l : ℝ, 0 < a → a ≤ t → t ≤ b → 0 ≤ ρ → b ≤ ρ ^ 2 → 0 ≤ l →
      l ≤ Real.log a → ρ ≤ l * (3 / 4 * l + 3 / 2) →
      √t ≤ Real.log t * (3 / 4 * Real.log t + 3 / 2) := by
    intro a b ρ l ha hat product_valuation_bound_relation_valuation_construction hρ hb hl hla rho_witness
    have h1 : √t ≤ ρ := by
      have := Real.sqrt_le_sqrt (product_valuation_bound_relation_valuation_construction.trans hb)
      rwa [Real.sqrt_sq hρ] at this
    have h2 : l ≤ Real.log t := hla.trans (Real.log_le_log ha hat)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ 3 / 4 * (Real.log t + l) + 3 / 2)]
  have lp : ∀ n : ℕ, Real.log ((2 : ℝ) ^ n) = n * Real.log 2 := fun n => by rw [Real.log_pow]
  rcases le_or_gt t 4 with h4 | h4
  · exact span_power 3 4 2 1 (by norm_num) ht h4 (by norm_num) (by norm_num) (by norm_num)
      log_three_at_least_one_zeta_zero_counting_bounds (by norm_num)
  rcases le_or_gt t 8 with z_sub_x_ne_zero | z_sub_x_ne_zero
  · have := lp 2
    norm_num at this
    exact span_power 4 8 2.83 1.3862 (by norm_num) h4.le z_sub_x_ne_zero (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 16 with pow_k_eq_16 | pow_k_eq_16
  · have := lp 3
    norm_num at this
    exact span_power 8 16 4 2.0794 (by norm_num) z_sub_x_ne_zero.le pow_k_eq_16 (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 64 with h_size_bound | h_size_bound
  · have := lp 4
    norm_num at this
    exact span_power 16 64 8 2.7725 (by norm_num) pow_k_eq_16.le h_size_bound (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 256 with mem_k | mem_k
  · have := lp 6
    norm_num at this
    exact span_power 64 256 16 4.1588 (by norm_num) h_size_bound.le mem_k (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 900 with h_pow_eq_2 | h_pow_eq_2
  · have := lp 8
    norm_num at this
    exact span_power 256 900 30 5.545 (by norm_num) mem_k.le h_pow_eq_2 (by norm_num) (by norm_num)
      (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 1024 with h_nonneg_1024_a | h_nonneg_1024_a
  · have := lp 9
    norm_num at this
    exact span_power 512 1024 32 6.2383 (by norm_num) (by linarith) h_nonneg_1024_a (by norm_num)
      (by norm_num) (by norm_num) (by rw [this]; linarith) (by norm_num)
  rcases le_or_gt t 2048 with h_step_bound_3 | h_step_bound_3
  · have := lp 10
    norm_num at this
    exact span_power 1024 2048 45.26 6.9314 (by norm_num) h_nonneg_1024_a.le h_step_bound_3 (by norm_num)
      (by norm_num) (by norm_num) (by rw [this]; linarith) (by norm_num)
  · have := lp 11
    norm_num at this
    exact span_power 2048 3000 54.78 7.6246 (by norm_num) h_step_bound_3.le ht' (by norm_num)
      (by norm_num) (by norm_num) (by rw [this]; linarith) (by norm_num)

theorem bound_on_by_log (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ 3000) :
    alternating_bilinear_trace_nondegenerate x ≤ 3 / 2 * √x * Real.log x := by
  have choice_q_H_pi_bound := Real.log_two_gt_d9
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfc : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have main_hypothesis_bundle_instance : 1 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos main_hypothesis_bundle_instance).ne'
  have h_j_bound_2 : ∀ y : ℝ, 2 ≤ y → y ≤ 3 → ∫ t in (2 : ℝ)..y, 1 / Real.log t ≤ 1.4428 := by
    intro y hy h_recursion_snd
    have hmono : ∫ t in (2 : ℝ)..y, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..y, 1 / Real.log 2 := by
      apply intervalIntegral.integral_mono_on hy (hfc 2 y le_rfl hy) intervalIntegrable_const
      intro t ht
      exact one_div_le_one_div_of_le linear_le_tower (Real.log_le_log (by norm_num) ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hc : 1 / Real.log 2 ≤ 1.4428 := by
      rw [div_le_iff₀ linear_le_tower]
      linarith
    have hc0 : 0 ≤ 1 / Real.log 2 := by positivity
    nlinarith
  have hsq : ∀ (y ρ : ℝ), 0 ≤ ρ → ρ ^ 2 ≤ y → ρ ≤ √y := by
    intro y ρ hρ h
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hρ] at this
  unfold alternating_bilinear_trace_nondegenerate
  rcases le_or_gt x 3 with h3 | h3
  · have h1 := h_j_bound_2 x hx h3
    have hs : (1.41 : ℝ) ≤ √x := hsq x 1.41 (by norm_num) (by norm_num; linarith)
    have hl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    nlinarith
  have hpos : ∀ t ∈ Set.uIcc (3 : ℝ) x, 3 ≤ t := by
    intro t ht
    rw [Set.uIcc_of_le h3.le] at ht
    exact ht.1
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) x, HasDerivAt (fun y => 3 / 2 * √y * Real.log y)
      (3 / 2 * (1 / (2 * √t)) * Real.log t + 3 / 2 * √t * t⁻¹) t := by
    intro t ht
    have height_of_finite_family_nonneg : 0 < t := by linarith [hpos t ht]
    have hs := (Real.hasDerivAt_sqrt height_of_finite_family_nonneg.ne').const_mul (3 / 2)
    exact hs.mul (Real.hasDerivAt_log height_of_finite_family_nonneg.ne')
  have alg_elem_in_bot_over_alg_closed : ContinuousOn (fun t => 3 / 2 * (1 / (2 * √t)) * Real.log t + 3 / 2 * √t * t⁻¹)
      (Set.uIcc (3 : ℝ) x) := by
    intro t ht
    have height_of_finite_family_nonneg : 0 < t := by linarith [hpos t ht]
    have hs0 : 2 * √t ≠ 0 := by positivity
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_const.mul (continuousAt_const.div
      (continuousAt_const.mul Real.continuous_sqrt.continuousAt) hs0)).mul
      (Real.continuousAt_log height_of_finite_family_nonneg.ne')).add
      ((continuousAt_const.mul Real.continuous_sqrt.continuousAt).mul
      (continuousAt_inv₀ height_of_finite_family_nonneg.ne'))
  have hmono : ∫ t in (3 : ℝ)..x, 1 / Real.log t ≤
      ∫ t in (3 : ℝ)..x, (3 / 2 * (1 / (2 * √t)) * Real.log t + 3 / 2 * √t * t⁻¹) := by
    apply intervalIntegral.integral_mono_on h3.le (hfc 3 x (by norm_num) h3.le)
      alg_elem_in_bot_over_alg_closed.intervalIntegrable
    intro t ht
    have height_of_finite_family_nonneg : 0 < t := by linarith [ht.1]
    have hs : 0 < √t := Real.sqrt_pos.2 height_of_finite_family_nonneg
    have hL : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hst : √t * √t = t := Real.mul_self_sqrt height_of_finite_family_nonneg.le
    have key := sqrt_log_quadratic_bound t ht.1 (ht.2.trans hx')
    have e1 : 3 / 2 * (1 / (2 * √t)) * Real.log t + 3 / 2 * √t * t⁻¹ =
        (3 / 4 * Real.log t + 3 / 2) / √t := by
      rw [show t⁻¹ = 1 / (√t * √t) by rw [hst, inv_eq_one_div]]
      field_simp
      ring
    rw [e1, div_le_div_iff₀ hL hs]
    nlinarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv alg_elem_in_bot_over_alg_closed.intervalIntegrable] at hmono
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfc 2 3 le_rfl (by norm_num))
    (hfc 3 x (by norm_num) h3.le)]
  have h1 := h_j_bound_2 3 (by norm_num) le_rfl
  have h_unit_valuation : (1.73 : ℝ) ≤ √3 := hsq 3 1.73 (by norm_num) (by norm_num)
  have h_witness_50 := log_three_at_least_one_zeta_zero_counting_bounds
  have ext_3 : (1.4428 : ℝ) ≤ 3 / 2 * √3 * Real.log 3 := by nlinarith
  linarith

end zeta_zero_counting_bounds
end invariant_function_structure
