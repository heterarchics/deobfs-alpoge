module

public import Proofs.sieve_density_frobenius
public import Proofs.ideal_prime_countability
public import Proofs.prime_ideal_norm_bounds_2
public import Proofs.prime_ideal_zeta_decomposition

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology NumberField


theorem dedekind_zeta_analytic_continuation (K : Type*) [Field K] [NumberField K] :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      dedekindZeta K w =
        Complex.exp (∑' p : Nat.Primes, (splitting_count_number_field K p : ℂ) * (p : ℂ) ^ (-w) + h w) := by
  refine ⟨fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, local_factor_correction K P.1 w,
    zeta_euler_product_differentiable K, fun w hw ↦ ?_⟩
  rw [← exp_log_sum_equals_dedekind_zeta K hw, ← zeta_function_prime_ideal_decomposition K hw,
    ← (summable_ideal_norm_power K hw).tsum_add (zeta_euler_product_summable K (by linarith))]
  congr 1
  refine tsum_congr fun P ↦ ?_
  simp only [local_factor_correction, ideal_norm_power]
  ring

end additive_combinatorics_sieve
