module

public import Proofs.group_indexed_integral_sum
public import Proofs.prime_sum_integral

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def finset_grid_indices (η β a Δ : ℝ) : Finset ℕ :=
  (Finset.range (⌈(a + Δ) / η⌉₊ + 1)).filter fun s => a ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ a + Δ

noncomputable def weighted_exp_sum_over_grid (η β a Δ : ℝ) (ψ : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(u / 2)) * ∑ s ∈ finset_grid_indices η β a Δ, Real.exp ((s : ℝ) * η / 2) * stepped_function_value η ψ s u

noncomputable def partial_sum_up_to_beta (η β : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), ψ k

open scoped Classical in
noncomputable def group_indexed_weighted_sum {κ : Type*} [Fintype κ] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (approximation_step_frobenius_approximation_convergence : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ) (w : κ → ℕ → ℝ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with approximation_step_frobenius_approximation_convergence i = τ, ∑ s ∈ S i,
    w i s * stepped_function_value η (φ τ ⌊(s : ℝ) * η⌋₊ (num i)) s u

open scoped Classical in
noncomputable def single_element_indicator_function_bump_function_integral_bounds (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_intro_28 : G) (n s : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => if h_intro_28 = τ then stepped_function_value η (φ τ ⌊(s : ℝ) * η⌋₊ n) s u else 0

noncomputable def piecewise_integral_average (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range R, if (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ then
    (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ else 0

end spectral_character_approximation.bump_function_integral_bounds
