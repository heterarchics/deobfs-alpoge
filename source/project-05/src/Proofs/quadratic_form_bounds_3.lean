module
public import Proofs.height_discriminant_bounds_3

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma scalar_multiple_preserves_nonmembership (l_pos : bad_reduction_sum_nondegenerate) {A B : ℤ}
    (hd : elliptic_curve_discriminant A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : elliptic_curve_points_type A B}
    (hQ : ¬ bad_reduction_at_p p Q) (m : ℕ) : ¬ bad_reduction_at_p p (m • Q) := by
  have h0 : ¬ bad_reduction_at_p p (0 : elliptic_curve_points_type A B) := fun h => h
  have hneg : ¬ bad_reduction_at_p p (-Q) := by
    simpa using l_pos A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact l_pos A B hd p hp h5 _ _ ih hneg

private lemma prime_not_divides_scaled_polynomial (l_pos : bad_reduction_sum_nondegenerate)
    (complexification_tensor_lift : factorial_smoothing_not_bad) (hL2 : twelve_smoothing_not_bad) {A B : ℤ} (hd : elliptic_curve_discriminant A B ≠ 0)
    (hr : no_high_power_divisibility A B) {p : ℕ} (hp : p ∈ small_large_primes_of_discriminant A B) (P : elliptic_curve_points_type A B)
    (m : ℕ) : ¬ bad_reduction_at_p p (m • (58).factorial • P) := by
  simp only [small_large_primes_of_discriminant, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, h_pow_le_pow⟩ := hp
  have h_extra_70 : (p : ℤ) ∣ elliptic_curve_discriminant A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 h_extra_70 hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact scalar_multiple_preserves_nonmembership l_pos hd hpp h5 h12 _
  · have hmul := complexification_tensor_lift A B hd p hpp h5 h_extra_70 hA P
    obtain ⟨c, hc⟩ : (padicValInt p (elliptic_curve_discriminant A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (elliptic_curve_discriminant A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact scalar_multiple_preserves_nonmembership l_pos hd hpp h5 hmul _

private lemma quadratic_le_four_pow (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma linear_times_linear_le_quadratic (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma bound_J_by_N_inequality {N c j J algebraic_height_bounds_3 galois_orbit_finiteness_2 S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (left_kernel_of_one_minus_eps : 0 ≤ J) (hCf : galois_orbit_finiteness_2 ≤ c) (top_val_eq : J / 20 - algebraic_height_bounds_3 ≤ S)
    (as_bound : N * (N - 1) / 2 * S ≤ galois_orbit_finiteness_2 * (4 * N) * j * J) : J ≤ 20 * N * |algebraic_height_bounds_3| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have h_pos_n : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - algebraic_height_bounds_3) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - algebraic_height_bounds_3) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left top_val_eq ha
      _ ≤ galois_orbit_finiteness_2 * (4 * N) * j * J := as_bound
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - algebraic_height_bounds_3) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - algebraic_height_bounds_3)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this h_pos_n
  have hCs : (N - 1) / 2 * algebraic_height_bounds_3 ≤ (N - 1) / 2 * |algebraic_height_bounds_3| :=
    mul_le_mul_of_nonneg_left (le_abs_self algebraic_height_bounds_3) (by linarith)
  have h_nonneg_product_10 : 0 ≤ c * j * J := mul_nonneg hcj left_kernel_of_one_minus_eps
  have h3 : J / 40 ≤ (N - 1) / 2 * |algebraic_height_bounds_3| := by nlinarith
  nlinarith [abs_nonneg algebraic_height_bounds_3]

private lemma base_exponent_equals_160c_plus_2 : base_exponent_param = 160 * derived_exponent + 2 := rfl

private lemma K_function_formula (K : ℕ) :
    (scaled_power_bound_valuation_height_bounds_5 K : ℝ) =
      20 * ((4 ^ (base_exponent_param - 1) : ℕ) : ℝ) * (linear_in_K K : ℝ) := by
  rw [scaled_power_bound_valuation_height_bounds_5]
  generalize base_exponent_param - 1 = m
  push_cast
  ring

private lemma add_order_bound_valuation_height_bounds_5 {K : ℕ} (morphism_evaluation_at_points : height_torsion_characterization)
    (h_prime_sum_height : prime_sum_height_inequality derived_exponent) (l_pos : bad_reduction_sum_nondegenerate) (complexification_tensor_lift : factorial_smoothing_not_bad)
    (hL2 : twelve_smoothing_not_bad) (h_remaining_19 : discriminant_log_lower_bound (linear_in_K K)) {A B : ℤ}
    (hd : elliptic_curve_discriminant A B ≠ 0) (hr : no_high_power_divisibility A B)
    (left_kernel_of_one_minus_eps : (scaled_power_bound_valuation_height_bounds_5 K : ℝ) < log_height_bound_valuation_height_bounds_5_3 A B) {P : elliptic_curve_points_type A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ (58).factorial * (2 * 4 ^ base_exponent_param) := by
  have hJ' := K_function_formula K
  set c : ℕ := derived_exponent with h_c_def
  set j : ℕ := base_exponent_param with base_exponent_param_2
  have hjc : j = 160 * c + 2 := base_exponent_equals_160c_plus_2
  set n : ℕ := 4 ^ (j - 1) with n_def
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [n_def, hj1, hjc]; exact quadratic_le_four_pow c
  set Q : elliptic_curve_points_type A B := (58).factorial • P with def_q
  have hQ : IsOfFinAddOrder Q := hP.nsmul
  have finrank_pos_3 : 0 < addOrderOf Q := hQ.addOrderOf_pos
  have add_order_bound : addOrderOf Q ≤ 2 * 4 ^ j := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    let e := Fintype.equivFin (Fin j → Fin 4)
    have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
    have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
      have := (e b).isLt
      omega
    let weighted_finsupp_set : (Fin j → Fin 4) → elliptic_curve_points_type A B := fun b => ((e b : ℕ) + 1) • Q
    have kernel_nonzero : ∀ b, weighted_finsupp_set b ≠ 0 := fun b =>
      nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
    have hinj : Function.Injective (fun b => (weighted_finsupp_set b).xRep) := by
      intro b b' hxy
      rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
      · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
          nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
            (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
        exact e.injective (Fin.ext (by omega))
      · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
          rw [add_nsmul]
          exact eq_neg_iff_add_eq_zero.mp h
        have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
        have := hidx b
        have := hidx b'
        omega
    have hT : ∀ p ∈ small_large_primes_of_discriminant A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ elliptic_curve_discriminant A B ∧
        ∀ b (i : ℕ), ¬ bad_reduction_at_p p ((2 ^ i) • weighted_finsupp_set b) := by
      intro p hp
      have hp' := hp
      simp only [small_large_primes_of_discriminant, Finset.mem_filter, Nat.mem_primeFactors] at hp'
      refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
      have he : (2 ^ i) • weighted_finsupp_set b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
        simp only [weighted_finsupp_set, def_q, smul_smul]
        rw [mul_assoc]
      rw [he]
      exact prime_not_divides_scaled_polynomial l_pos complexification_tensor_lift hL2 hd hr hp P _
    have as_bound := h_prime_sum_height A B hd j (by omega) weighted_finsupp_set kernel_nonzero hinj (small_large_primes_of_discriminant A B) hT
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ b, canonical_height_valuation_height_bounds_5_3 (weighted_finsupp_set b) = 0 :=
      Finset.sum_eq_zero fun b _ => (morphism_evaluation_at_points A B hd (weighted_finsupp_set b)).2 hQ.nsmul
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero, zero_add] at as_bound
    have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
      rw [n_def]
      push_cast
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    have h_a4_ne_zero : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [n_def]; push_cast; rfl
    rw [h4, h_a4_ne_zero] at as_bound
    have h_n_inl : 160 * c * j + 2 ≤ n := by
      have := linear_times_linear_le_quadratic c
      rw [← hjc] at this
      exact le_trans this hnj
    have term_pioyel : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h_n_inl
    have j_squared_eq_neg_one : 0 ≤ log_height_bound_valuation_height_bounds_5_3 A B :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    have log_height_upper_bound_height_bounds_and_monotonicity := bound_J_by_N_inequality term_pioyel (Nat.cast_nonneg c) (Nat.cast_nonneg j) j_squared_eq_neg_one le_rfl
      (h_remaining_19 A B hd hr) as_bound
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at log_height_upper_bound_height_bounds_and_monotonicity
    linarith
  have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mul_comm, ← smul_smul, ← def_q, addOrderOf_nsmul_eq_zero]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) finrank_pos_3) hdvd).trans
    (Nat.mul_le_mul_left _ add_order_bound)

private lemma add_order_bound_by_H (morphism_evaluation_at_points : height_torsion_characterization)
    (approx_spec_factorization : height_approximation_bound_valuation_height_bounds_5 base_exponent_eight) (h_param_8 : bounded_height_point_count) {A B : ℤ}
    (hd : elliptic_curve_discriminant A B ≠ 0) {H : ℕ} (left_kernel_of_one_minus_eps : log_height_bound_valuation_height_bounds_5_3 A B ≤ H) {P : elliptic_curve_points_type A B}
    (hP : IsOfFinAddOrder P) : addOrderOf P ≤ exponential_in_H (base_exponent_eight * H) := by
  set s : Finset (elliptic_curve_points_type A B) := (Finset.range (addOrderOf P)).image (fun k => k • P)
    with h_s_def
  have hcard : s.card = addOrderOf P := by
    rw [h_s_def, Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' degree_le_x
    exact nsmul_injOn_Iio_addOrderOf (by simpa using hk) (by simpa using hk') degree_le_x
  have h_log_height_sum : ∀ Q ∈ s, Q.naiveHeight ≤ ((base_exponent_eight * H : ℕ) : ℝ) := by
    intro Q hQ
    rw [h_s_def, Finset.mem_image] at hQ
    obtain ⟨k, -, rfl⟩ := hQ
    have h0 : canonical_height_valuation_height_bounds_5_3 (k • P) = 0 := (morphism_evaluation_at_points A B hd (k • P)).2 hP.nsmul
    have hc := approx_spec_factorization A B hd (k • P)
    rw [h0, zero_sub, abs_neg] at hc
    have z_sub_x_ne_zero : (base_exponent_eight : ℝ) = 8 := by norm_num [base_exponent_eight]
    rw [z_sub_x_ne_zero] at hc
    rw [Nat.cast_mul, z_sub_x_ne_zero]
    have := le_abs_self (k • P).naiveHeight
    nlinarith
  rw [← hcard]
  exact h_param_8 A B hd _ s h_log_height_sum

public theorem main_theorem_instance_valuation_height_bounds_5_3 : conclusion_prop_b := by
  intro K morphism_evaluation_at_points approx_spec_factorization h_prime_sum_height l_pos complexification_tensor_lift hL2 h_remaining_19 h_param_8 A B hd hr P hP
  rw [combined_bound_valuation_height_bounds_5_3]
  by_cases left_kernel_of_one_minus_eps : log_height_bound_valuation_height_bounds_5_3 A B ≤ (scaled_power_bound_valuation_height_bounds_5 K : ℝ)
  · exact (add_order_bound_by_H morphism_evaluation_at_points approx_spec_factorization h_param_8 hd left_kernel_of_one_minus_eps hP).trans (le_max_right _ _)
  · exact (add_order_bound_valuation_height_bounds_5 morphism_evaluation_at_points h_prime_sum_height l_pos complexification_tensor_lift hL2 h_remaining_19 hd hr (not_le.mp left_kernel_of_one_minus_eps) hP).trans
      (le_max_left _ _)

end valuation_height_bounds_4
