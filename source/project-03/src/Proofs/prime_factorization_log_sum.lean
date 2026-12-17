module
public import Proofs.coprime_factorization_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem factorization_positive_on_prime_factors {M l : ℕ} (hl : l ∈ M.primeFactors) :
    1 ≤ M.factorization l :=
  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))

theorem prime_factors_of_prime_power_product {S : Finset ℕ} {g : ℕ → ℕ} (hS : ∀ q ∈ S, q.Prime)
    (hg : ∀ q ∈ S, g q ≠ 0) (l : ℕ) : l ∈ (∏ q ∈ S, q ^ g q).primeFactors ↔ l ∈ S := by
  have kernel_nonzero : ∏ q ∈ S, q ^ g q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  rw [Nat.mem_primeFactors_of_ne_zero kernel_nonzero]
  constructor
  · rintro ⟨hl, hdvd⟩
    obtain ⟨q, hq, hlq⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun q => q ^ g q)).mp hdvd
    have h_l_eq_q : l = q := (Nat.prime_dvd_prime_iff_eq hl (hS q hq)).mp (hl.dvd_of_dvd_pow hlq)
    exact h_l_eq_q ▸ hq
  · intro hl
    exact ⟨hS l hl, dvd_trans (dvd_pow_self l (hg l hl)) (Finset.dvd_prod_of_mem (fun q => q ^ g q) hl)⟩

theorem log_of_prime_power_product_diophantine_approximation_bounds_3 {s : Finset ℕ} (hs : ∀ l ∈ s, l ≠ 0) (g : ℕ → ℕ) :
    Real.log ((∏ l ∈ s, l ^ g l : ℕ) : ℝ) = ∑ l ∈ s, (g l : ℝ) * Real.log l := by
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro l hl
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (hs l hl))

theorem log_abs_integer_prime_factorization (m : ℤ) :
    Real.log |(m : ℝ)| = ∑ l ∈ m.natAbs.primeFactors, (m.natAbs.factorization l : ℝ) * Real.log l := by
  have habs : |(m : ℝ)| = ((m.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

theorem log_sum_inequality_main : log_sum_inequality_diophantine_approximation_bounds_3 := by
  intro matrix_reduction n r a₀ y m hr hnr hn _hm
  have h_ball_sphere_product : m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m) ⊆ m.natAbs.primeFactors :=
    Finset.filter_subset _ _
  have nonvanishing_log_representation : ∀ l ∈ m.natAbs.primeFactors, 0 ≤ Real.log l := fun l hl =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le)
  have hT : (residual_part a₀ y m).primeFactors = m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m) := by
    ext l
    unfold residual_part
    exact prime_factors_of_prime_power_product (fun q hq => Nat.prime_of_mem_primeFactors (h_ball_sphere_product hq))
      (fun q hq => Nat.one_le_iff_ne_zero.mp (factorization_positive_on_prime_factors (h_ball_sphere_product hq))) l
  have eval_fiber_at_infinity : Real.log (residual_part a₀ y m) = ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m),
      (m.natAbs.factorization l : ℝ) * Real.log l := by
    unfold residual_part
    exact log_of_prime_power_product_diophantine_approximation_bounds_3 (fun q hq => (Nat.prime_of_mem_primeFactors (h_ball_sphere_product hq)).ne_zero) _
  have hU : ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (filtered_prime_power r e a₀ y m) =
      ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m),
        ((adjusted_exponent_diophantine_approximation_bounds_3 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
          ((threshold_divisor r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
    have h1 : ∀ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (filtered_prime_power r e a₀ y m) =
        ∑ l ∈ (m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m)).filter
            (fun l => adjusted_exponent_diophantine_approximation_bounds_3 r (m.natAbs.factorization l) = e),
          ((adjusted_exponent_diophantine_approximation_bounds_3 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((threshold_divisor r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
      intro e _
      unfold filtered_prime_power
      rw [hT, log_of_prime_power_product_diophantine_approximation_bounds_3 (fun q hq => (Nat.prime_of_mem_primeFactors
        (h_ball_sphere_product (Finset.filter_subset _ _ hq))).ne_zero) (fun l => threshold_divisor r (m.natAbs.factorization l)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [(Finset.mem_filter.mp hl).2]
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (matrix_reduction n r _ hn hr hnr (factorization_positive_on_prime_factors (h_ball_sphere_product hl))).1)) _
  have key : ∀ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m),
      (m.natAbs.factorization l : ℝ) * Real.log l -
          ((adjusted_exponent_diophantine_approximation_bounds_3 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((threshold_divisor r (m.natAbs.factorization l) : ℝ) * Real.log l) ≤
        ((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
          n / r * ((m.natAbs.factorization l : ℝ) * Real.log l) := by
    intro l hl
    have h3 := (matrix_reduction n r _ hn hr hnr (factorization_positive_on_prime_factors (h_ball_sphere_product hl))).2.2
    rw [Nat.cast_mul, min_comm] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (nonvanishing_log_representation l (h_ball_sphere_product hl))
    calc _ = ((m.natAbs.factorization l : ℝ) - (threshold_divisor r (m.natAbs.factorization l) : ℝ) *
          ((adjusted_exponent_diophantine_approximation_bounds_3 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ)) * Real.log l := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have h1 := Finset.sum_le_sum key
  have e1 : ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m),
      ((m.natAbs.factorization l : ℝ) * Real.log l -
          ((adjusted_exponent_diophantine_approximation_bounds_3 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((threshold_divisor r (m.natAbs.factorization l) : ℝ) * Real.log l)) =
      ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m),
          (m.natAbs.factorization l : ℝ) * Real.log l -
        ∑ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m),
          ((adjusted_exponent_diophantine_approximation_bounds_3 r (m.natAbs.factorization l) - (n - 1) : ℕ) : ℝ) *
            ((threshold_divisor r (m.natAbs.factorization l) : ℝ) * Real.log l) := by
    rw [Finset.sum_sub_distrib]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg h_ball_sphere_product (f := fun l =>
      ((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
        n / r * ((m.natAbs.factorization l : ℝ) * Real.log l))
    (fun l hl _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (nonvanishing_log_representation l hl))
      (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (nonvanishing_log_representation l hl))))
  have eval_rename_sum_inr_eq_aeval_map : ∑ l ∈ m.natAbs.primeFactors, (((min (n - 1) (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l +
        n / r * ((m.natAbs.factorization l : ℝ) * Real.log l)) =
      defect_sum (n - 1) m + n / r * Real.log |(m : ℝ)| := by
    unfold defect_sum
    rw [Finset.sum_add_distrib, log_abs_integer_prime_factorization, Finset.mul_sum]
  linarith [h1, e1, h2, eval_rename_sum_inr_eq_aeval_map, eval_fiber_at_infinity, hU]

end bounded_height_framework.diophantine_approximation_bounds_2
