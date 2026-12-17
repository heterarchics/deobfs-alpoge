module

public import Proofs.prime_sum_integral_identities

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

theorem abs_integrated_cutoff_function_bound {y t : ℝ} (hy0 : 0 ≤ y) (specialization_transfer_preservation_polynomial_evaluation_and_n : y ≤ rexp t) (ht : 0 ≤ t) :
    |integrated_cutoff_function y| ≤ 4 + t := by
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [antiderivative_cubic_on_unit_interval hy0 hy1, abs_le]
    have h2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    have h32 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have h_t_pow : y ^ 4 ≤ y ^ 3 := by nlinarith
    have h21 : y ^ 2 ≤ y := by nlinarith
    constructor <;> nlinarith
  · rw [antiderivative_log_above_one hy1.le]
    have h_last_bound_4 : 0 ≤ Real.log y := Real.log_nonneg hy1.le
    have hlt : Real.log y ≤ t := by
      rw [← Real.log_exp t]
      exact Real.log_le_log (by linarith) specialization_transfer_preservation_polynomial_evaluation_and_n
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem tsum_primes_finite_support {a : ℕ → ℝ} (hfin : (Function.support a).Finite)
    (G : ℕ → ℝ) :
    ∑' p : Nat.Primes, a p * G p = ∑ n ∈ hfin.toFinset, if n.Prime then a n * G n else 0 := by
  rw [tsum_over_primes_as_tsum_over_naturals fun n => a n * G n]
  refine tsum_eq_sum fun n hn => ?_
  have h : a n = 0 := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hn
  simp [h]

end additive_combinatorics_sieve
