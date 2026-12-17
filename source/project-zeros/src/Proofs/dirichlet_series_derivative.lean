module

public import Proofs.prime_lseries_dirichlet

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

theorem dirichlet_series_deriv_at {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖a n‖ ≤ C) {w : ℂ}
    (hw : 1 < w.re) :
    HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z))
      (-∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w)) w := by
  have hf : (fun z : ℂ => ∑' p : Nat.Primes, a p * (p : ℂ) ^ (-z)) = LSeries (prime_indicator_function a) := by
    funext z
    exact tsum_primes_eq_lseries a z
  have hg : ∑' p : Nat.Primes, (a p * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) =
      LSeries (prime_indicator_function fun n => a n * (Real.log n : ℂ)) w :=
    tsum_primes_eq_lseries (fun n => a n * (Real.log n : ℂ)) w
  have hl : LSeries.logMul (prime_indicator_function a) = prime_indicator_function fun n => a n * (Real.log n : ℂ) := by
    funext n
    simp only [LSeries.logMul, prime_indicator_function]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have hab : LSeries.abscissaOfAbsConv (prime_indicator_function a) < w.re :=
    (bounded_prime_coeff_abscissa_le_one hC).trans_lt (by exact_mod_cast hw)
  rw [hf, hg, ← hl]
  exact LSeries_hasDerivAt hab

end additive_combinatorics_sieve.dirichlet_l_function_rh
