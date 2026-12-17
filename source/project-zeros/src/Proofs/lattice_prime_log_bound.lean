module

public import Proofs.sieve_density_frobenius
public import Proofs.truncation_weight_sieve
public import Proofs.dyadic_prime_sum

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology NumberField


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem b_over_log_tends_to_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => b / Real.log x) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul b
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos hb (Real.log_pos hx)

theorem lattice_is_finite : set_has_positive_density_lower_bound (totally_split_primes_set L) := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := main_term_log_asymptotic L
  obtain ⟨C, hC, c_plus_eps_pos⟩ := prime_log_weight_bound_near_zero
  set n : ℝ := (Module.finrank ℚ L : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Module.finrank_pos
  set K₀ := max K 0 with hK₀
  set M := rexp (3 * n + 2 * K₀) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have omega1_relation : 0 < M := by positivity
  set a := 1 / (M * rexp 1 * C * A) with ha
  have ha0 : 0 < a := by positivity
  set B := C / a + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, 1, one_pos, ?_⟩
  have t1 := b_over_log_tends_to_zero ha0
  have t2 := b_over_log_tends_to_zero (mul_pos omega1_relation ha0)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := b_over_log_tends_to_zero (by positivity : (0 : ℝ) < 1 / A)
  filter_upwards [t1.eventually hK, t2.eventually hK, t1.eventually c_plus_eps_pos, bound_on_bind_one_pow_lie_lattice_entry_bounds.eventually c_plus_eps_pos,
    eventually_gt_atTop 1] with x h1 h2 h3 h4 hx
  have rank_subset_le : 0 < Real.log x := Real.log_pos hx
  set ε := a / Real.log x with hε
  have hε0 : 0 < ε := div_pos ha0 rank_subset_le
  have h_three_le_m_eps : M * a / Real.log x = M * ε := by rw [hε, mul_div_assoc]
  have hη : 1 / A / Real.log x = 1 / (A * Real.log x) := by rw [div_div]
  rw [h_three_le_m_eps] at h2
  rw [hη] at h4
  set φ₁ := ∑' m, ideal_norm_weight L ε m
  set φ₂ := ∑' m, ideal_norm_weight L (M * ε) m
  have h_log_nonneg_16 : Real.log (1 / (M * ε)) = Real.log (1 / ε) - Real.log M := by
    rw [show 1 / (M * ε) = (1 / ε) / M by field_simp, Real.log_div (by positivity) omega1_relation.ne']
  have hdiff : 3 ≤ φ₁ - φ₂ := by
    have w_bound_2 : Real.log M = 3 * n + 2 * K₀ := Real.log_exp _
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).2
    rw [h_log_nonneg_16, w_bound_2] at a2
    have k_subset_k' : K ≤ K₀ := le_max_left _ _
    have : 3 * n ≤ n * (φ₁ - φ₂) := by nlinarith
    nlinarith
  have hs1 := ideal_norm_weight_summable L hε0
  have pfaffian_as_determinant_of_submatrix := ideal_norm_weight_summable L (mul_pos omega1_relation hε0)
  have h_ball_bound_2 : ∀ m ∉ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, truncation_weight_indicator L x A B m = 0 := fun m hm => by
    simp [truncation_weight_indicator, hm]
  have theta_series_eq : Summable (truncation_weight_indicator L x A B) := summable_of_ne_finset_zero h_ball_bound_2
  have hsa := (prime_log_weight_summable (by positivity : (0 : ℝ) < 1 / (A * Real.log x))).mul_left
    (M * ε * rexp 1)
  have quadratic_form_bound_by_rank := (prime_log_weight_summable hε0).mul_left (1 / (B * Real.log x))
  have hsum : φ₁ - φ₂ ≤ M * ε * rexp 1 * ∑' m, prime_log_weight (1 / (A * Real.log x)) m +
      ∑' m, truncation_weight_indicator L x A B m + 1 / (B * Real.log x) * ∑' m, prime_log_weight ε m := by
    rw [← Summable.tsum_sub hs1 pfaffian_as_determinant_of_submatrix, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add hsa theta_series_eq, ← Summable.tsum_add (hsa.add theta_series_eq) quadratic_form_bound_by_rank]
    exact Summable.tsum_le_tsum (fun m => smoothed_sum_inequality L hx hA hB0 hε0 hM1 m)
      (hs1.sub pfaffian_as_determinant_of_submatrix) ((hsa.add theta_series_eq).add quadratic_form_bound_by_rank)
  have ideal_restriction_norm_bound : M * ε * rexp 1 * ∑' m, prime_log_weight (1 / (A * Real.log x)) m ≤ 1 := by
    calc M * ε * rexp 1 * ∑' m, prime_log_weight (1 / (A * Real.log x)) m
        ≤ M * ε * rexp 1 * (C / (1 / (A * Real.log x))) := by gcongr
      _ = 1 := by
        rw [hε, ha]
        field_simp
  have h_pow_bound_20 : 1 / (B * Real.log x) * ∑' m, prime_log_weight ε m ≤ 1 := by
    calc 1 / (B * Real.log x) * ∑' m, prime_log_weight ε m ≤ 1 / (B * Real.log x) * (C / ε) := by
          gcongr
      _ = C / (a * B) := by
          rw [hε]
          field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity), hB, mul_add, mul_div_cancel₀ _ ha0.ne']
          linarith
  have hmid : ∑' m, truncation_weight_indicator L x A B m =
      ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ totally_split_primes_set L, (1 : ℝ) / q := by
    rw [tsum_eq_sum h_ball_bound_2, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => by simp [truncation_weight_indicator, hm]
  rw [← hmid]
  linarith

open scoped Classical in
theorem exists_prime_sum_log_bound {A : ℝ} (hA : 0 < A) :
    ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ Y : ℝ, x ^ A ≤ Y ∧ Y ≤ x ^ B ∧
      c * Y ≤ ∑ p ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with p ∈ totally_split_primes_set L, Real.log p := by
  obtain ⟨B', c', hc', homogeneous_form_eval_diophantine_approximation_main_2⟩ := lattice_is_finite L A hA
  set D := max (B' - A) 0 / Real.log 2 with hD
  have hD0 : 0 ≤ D := div_nonneg (le_max_right _ _) (Real.log_nonneg one_le_two)
  refine ⟨B', A * c' / (D + 1), by positivity, ?_⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, eventually_ge_atTop (rexp 1)] with x hx hxe
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hxe
  have rank_subset_le : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hx0 : 1 ≤ x ^ A := Real.one_le_rpow hx1.le hA.le
  have h_analytic_2 : x ^ A ≤ x ^ B' := by
    obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (by linarith : (∑ q ∈ Finset.Icc ⌈x ^ A⌉₊
      ⌊x ^ B'⌋₊ with q ∈ totally_split_primes_set L, (1 : ℝ) / q) ≠ 0)
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    calc x ^ A ≤ q := Nat.ceil_le.mp hq.1.1
      _ ≤ x ^ B' := (Nat.le_floor_iff (by positivity)).mp hq.1.2
  obtain ⟨j, witness_exists, h_j_single, h_dyadic_prime_sum⟩ := dyadic_interval_prime_sum (totally_split_primes_set L) hx0 h_analytic_2 hx
  set J := ⌊Real.logb 2 (x ^ B' / x ^ A)⌋₊ with left_kernel_of_one_minus_eps
  set Y := (2 : ℝ) ^ j * x ^ A with hY
  have y_in_z_set : x ^ A ≤ Y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have h_r_bound_le_qy : 1 ≤ Y := hx0.trans y_in_z_set
  refine ⟨Y, y_in_z_set, h_j_single, ?_⟩
  have h_log_y_eq : A * Real.log x ≤ Real.log Y := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) y_in_z_set
  have h_j_le_integral : (J : ℝ) + 1 ≤ (D + 1) * Real.log x := by
    have h_logb_mul_log : Real.logb 2 (x ^ B' / x ^ A) = (B' - A) * Real.log x / Real.log 2 := by
      rw [Real.logb, Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
      ring
    have h1 : (J : ℝ) ≤ D * Real.log x := by
      calc (J : ℝ) ≤ Real.logb 2 (x ^ B' / x ^ A) :=
            Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr h_analytic_2))
        _ = (B' - A) * Real.log x / Real.log 2 := h_logb_mul_log
        _ ≤ max (B' - A) 0 * Real.log x / Real.log 2 := by
            gcongr
            exact le_max_left _ _
        _ = D * Real.log x := by
            rw [hD]
            ring
    nlinarith
  have j_squared_eq_neg_one : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  calc A * c' / (D + 1) * Y = Y * (A * Real.log x) * (c' / ((D + 1) * Real.log x)) := by
        field_simp
    _ ≤ Y * Real.log Y * (c' / ((J : ℝ) + 1)) := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg h_r_bound_le_qy)
    _ ≤ Y * Real.log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ totally_split_primes_set L, (1 : ℝ) / q := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg h_r_bound_le_qy)
    _ ≤ _ := prime_sum_log_weighted_bound (totally_split_primes_set L) h_r_bound_le_qy

end additive_combinatorics_sieve
