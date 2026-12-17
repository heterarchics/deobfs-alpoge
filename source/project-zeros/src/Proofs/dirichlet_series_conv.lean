module

public import Proofs.lipschitz_integrability_2
public import Proofs.dirichlet_series_continuation

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology NumberField


theorem dirichlet_series_convergence_right_half_plane {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_approx_cond_14 : valid_smoothing_weights sh) {𝒬 : Set ℕ} (valuation_matrix : set_has_positive_density_lower_bound 𝒬) {δ : ℝ} (hδ : 0 < δ) (h_delta_prime_bound : δ ≤ 1 / 2)
    (h : sieve_inequality_with_arbitrary_subset sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  obtain ⟨ℓ, hℓ⟩ := integrability_of_shifted_exponential h_approx_cond_14 valuation_matrix hδ h_delta_prime_bound h c
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  obtain ⟨u, hu, hu'⟩ := dirichlet_series_meromorphic_continuation (h_approx_cond_14.1 c) (h_approx_cond_14.entry_le_one c) hα hα'
    hδ hℓ
  refine ⟨u, hu, fun w hw => ?_⟩
  rw [hu' w hw]
  push_cast
  rfl

end additive_combinatorics_sieve
