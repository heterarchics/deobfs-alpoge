module

public import Proofs.chebyshev_theta_integral
public import Proofs.chebyshev_theta_deriv
public import Proofs.lambert_w_transform
public import Proofs.mellin_prime_sum

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

theorem lipschitz_on_nonneg_reals :
    ∃ L : NNReal, LipschitzOnWith L log_transformed_prime_integral (Set.Ici 0) := by
  refine ⟨1, LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_⟩
  have hc := continuous_f_exp_times_exp_neg_minus_one
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, log_transformed_prime_integral, log_transformed_prime_integral,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := fun u : ℝ => chebyshev_theta_sum (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact f_exp_times_exp_neg_minus_one_bounded u
  rw [Real.norm_eq_abs, one_mul] at hb
  exact hb

theorem laplace_transform_prime_sum {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (log_transformed_prime_integral t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1))
        - 1 / s) := by
  rw [laplace_transform_lambert_w hs, laplace_transform_derivative_expansion hs,
    mellin_transform_prime_sum (w := s + 1) (by simp only [Complex.add_re, Complex.one_re]; linarith)]

end additive_combinatorics_sieve
