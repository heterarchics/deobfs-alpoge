module

public import Proofs.galois_chebotarev_dirichlet
public import Proofs.dirichlet_series_conv
public import Proofs.lattice_prime_log_bound
public import Proofs.splitting_density_formula
public import Proofs.half_plane_analytic_continuation

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

open NumberField

theorem analytic_continuation_of_prime_sum (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → sieve_inequality_with_arbitrary_subset (arith_frob_density L) (totally_split_primes_set L) δ)
    (c : L ≃ₐ[ℚ] L) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (arith_frob_density L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  refine analytic_continuation_extension_additive_combinatorics_sieve fun δ hδ h_delta_prime_bound => ?_
  exact dirichlet_series_convergence_right_half_plane (galois_sum_multiplicative L) (lattice_is_finite L) hδ h_delta_prime_bound.le
    (h δ hδ h_delta_prime_bound) c

end additive_combinatorics_sieve.dirichlet_l_function_rh
