import Proofs.field_extension_valuation_bounds

namespace bounded_height_framework.smooth_proper_integral_curve
open Module NumberField

def bounded_height_approximation_property (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → bounded_height_by_presentation γ n minimal_bound_def ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus_2 = γ → P.frame_degree = n - 1 → minimal_bound_def F P ≤ (1 + ε) * P.arithmetic_invariant + G s

theorem property_implies_bounded_approximation {G : ℕ → ℕ} (affine_ratio_map : height_upper_bound_with_growth G) : bounded_height_approximation_property G := by
  refine fun γ n hn hyp => ⟨uniform_bound_property_field_extension_valuation_3 γ n hn hyp, fun r s ε hr hs hε F _ _ deg P gen e => ?_⟩
  have h₁ := growth_bound_from_disc_mordell_and_error_bound is_adic_complete_span_p additive_error_bound_main affine_ratio_map s F P (deg.trans hr) (by omega) (by omega)
  have h₂ : 1 / ((s : ℝ) + 1) ≤ ε := by rwa [div_le_iff₀ (by positivity)]
  nlinarith [P.pair_component_nonneg]

end bounded_height_framework.smooth_proper_integral_curve
