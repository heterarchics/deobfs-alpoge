module

public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity

@[expose] public section

namespace additive_combinatorics_sieve

open Complex LSeries

noncomputable def prime_indicator_function (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem tsum_primes_eq_lseries (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (prime_indicator_function g) w := by
  have h0 : prime_indicator_function g 0 = 0 := by simp [prime_indicator_function, Nat.not_prime_zero]
  have hsupp : Function.support (fun n => term (prime_indicator_function g) w n) ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    by_contra hp
    refine hn ?_
    simp only [term_def₀ h0]
    simp only [Set.mem_ofPred_eq] at hp
    simp [prime_indicator_function, hp]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun p => ?_
  rw [term_def₀ h0]
  simp [prime_indicator_function, p.2]

theorem log_mul_prime_indicator (s : ℕ → ℝ) :
    logMul (prime_indicator_function fun n => (s n : ℂ)) = prime_indicator_function fun n => (s n * Real.log n : ℂ) := by
  funext n
  simp only [logMul, prime_indicator_function]
  split_ifs
  · rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring
  · simp

theorem bounded_prime_coeff_abscissa_le_one {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (prime_indicator_function g) ≤ 1 := by
  refine abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ => ?_⟩
  simp only [prime_indicator_function]
  split_ifs with hp
  · exact (hC n hp).trans (le_max_left _ _)
  · simp

theorem log_mul_LSeries_summable {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable (logMul (prime_indicator_function g)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
    rw [abscissaOfAbsConv_logMul]
    exact (bounded_prime_coeff_abscissa_le_one hC).trans_lt (by exact_mod_cast hw))

theorem prime_coeff_bound_by_finset_sum {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    ∀ n, n.Prime → ‖g n‖ ≤ ∑ q ∈ S, ‖g q‖ := by
  intro n hn
  by_cases h : n ∈ S
  · exact Finset.single_le_sum (f := fun q => ‖g q‖) (fun q _ => norm_nonneg _) h
  · rw [hS n h hn, norm_zero]
    exact Finset.sum_nonneg fun q _ => norm_nonneg _

theorem coeff_zero_outside_finset {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) {n : ℕ} (hn : n ∉ S) : prime_indicator_function g n = 0 := by
  unfold prime_indicator_function
  split_ifs with hp
  · exact hS n hn hp
  · rfl

theorem LSeries_finite_sum {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0)
    (w : ℂ) : LSeries (prime_indicator_function g) w = ∑ n ∈ S, prime_indicator_function g n * (n : ℂ) ^ (-w) := by
  have h0 : prime_indicator_function g 0 = 0 := by simp [prime_indicator_function, Nat.not_prime_zero]
  rw [LSeries, tsum_eq_sum fun n hn => by
    rw [term_def₀ h0, coeff_zero_outside_finset hS hn, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => term_def₀ h0 w n

theorem LSeries_differentiable_finite_support {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (prime_indicator_function g)) := by
  have : LSeries (prime_indicator_function g) = fun w => ∑ n ∈ S, prime_indicator_function g n * (n : ℂ) ^ (-w) :=
    funext (LSeries_finite_sum hS)
  rw [this]
  intro w
  refine DifferentiableAt.fun_sum fun n _ => ?_
  by_cases hn : (n : ℂ) = 0
  · have : prime_indicator_function g n = 0 := by
      have hn' : n = 0 := by exact_mod_cast hn
      simp [prime_indicator_function, hn', Nat.not_prime_zero]
    simp [this]
  · exact (differentiableAt_id.neg.const_cpow (Or.inl hn)).const_mul _

end additive_combinatorics_sieve
