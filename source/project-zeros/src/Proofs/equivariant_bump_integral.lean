module

public import Proofs.weighted_grid_sum_defs

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem equivariant_bump_function_integral_bounds {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (η : ℝ)
    (φ : G → ℕ → ℕ → ℕ → ℝ) (approximation_step_frobenius_approximation_convergence : ι → G) (num start : ι → ℕ) :
    group_indexed_step_sum η φ (fun k => approximation_step_frobenius_approximation_convergence (e k)) (fun k => num (e k)) (fun k => start (e k)) =
      group_indexed_step_sum η φ approximation_step_frobenius_approximation_convergence num start := by
  classical
  funext τ u
  unfold group_indexed_step_sum
  rw [Finset.sum_filter, Finset.sum_filter]
  convert Equiv.sum_comp e (fun i => if approximation_step_frobenius_approximation_convergence i = τ then
    stepped_function_value η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0) using 1

end spectral_character_approximation.bump_function_integral_bounds
