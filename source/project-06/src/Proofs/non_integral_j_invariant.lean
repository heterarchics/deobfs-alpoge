module
public import Proofs.weierstrass_modular_invariant
public import Proofs.lattice_multiplier_integrality
public import Proofs.supersingular_height_bound

@[expose] public section

namespace valuation_height_bounds_3

theorem non_integral_j_invariant_implies_curve_property {F : Type} [Field F] (W : WeierstrassCurve F)
    (hj : ¬ IsIntegral ℤ (j_invariant_variant W)) : cm_by_integer_multiplication W := by
  intro σ L hL α hα
  by_contra hn
  obtain ⟨τ, μ, hμ, h_det_bound⟩ := period_pair_normalized_form L
  have hα' : ∀ ω ∈ (period_pair_of_upper_half_plane τ μ hμ).lattice, α * ω ∈ (period_pair_of_upper_half_plane τ μ hμ).lattice := by
    rw [← h_det_bound]
    exact hα
  have hint : IsIntegral ℤ (modular_j_invariant_ratio τ) :=
    lattice_multiplier_integrality hμ (fun n h => hn ⟨n, h⟩) hα'
  have heq : σ (j_invariant_variant W) = modular_j_invariant_ratio τ := by
    rw [← weierstrass_c4_cubed_over_delta hL hμ h_det_bound, j_invariant_variant, map_div₀, map_pow,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  rw [← heq] at hint
  exact hj ((isIntegral_algHom_iff σ.toIntAlgHom σ.injective).1 hint)

end valuation_height_bounds_3
