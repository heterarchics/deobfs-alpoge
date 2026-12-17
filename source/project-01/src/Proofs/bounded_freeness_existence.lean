module
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain

theorem main_existence_under_hypotheses_gaussian_theta_transformations (h₂ : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) (h₃ : lattice_implies_arithmetic_nonvanishing_gaussian_theta_transformations_3)
    (h₄ : nonvanishing_implies_bounded_ratios) (h₅ : differential_form_expansion_in_adjoined_basis) (h₆ : nonvanishing_and_expansion_imply_representability) (h₇ : main_implication_chain_gaussian_theta_transformations_3)
    (h₈ : ∀ g, @implies_gaussian_theta_transformations_2 g) (h₉ : ∀ g, @implies_height_upper_bound g) : uniform_height_upper_bound := by
  have hnz := h₃ h₂
  have hlc := h₇ (h₄ hnz) (h₆ hnz h₅)
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hlc g
  refine ⟨M₁, hM₁, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  exact h₉ g L _ m (h₈ g L _ m (hA M hM hdvd τ hτ L i y hy F ρ hρ m hm))

theorem secondary_existence_under_hypotheses (hA : uniform_height_upper_bound) (h₁₀ : eventually_nonneg_height_with_primitive_root)
    (h₁₁ : ∀ g, @bounded_and_nonneg_implies_finite_support g) : uniform_bound_and_finite_support := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hA g
  obtain ⟨M₂, hM₂, hB⟩ := h₁₀ g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  have hc := hA M hM d₁ τ hτ L i y hy F ρ hρ m hm
  exact ⟨hc, h₁₁ g L _ m hc (hB M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm)⟩

end bounded_height_framework_2.gaussian_theta_transformations
