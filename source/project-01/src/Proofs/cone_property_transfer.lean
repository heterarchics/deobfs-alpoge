module
public import Proofs.cone_witt_polynomial

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem cone_property_implication_result (P : Cone → ℕ → ℕ → ℕ → Prop)
    (hcone : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.is_theta_compatible g M ∧ P 𝒞 g (g * dimension_formula_g g - 2) b)
    (cone_witt_cond : ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → P 𝒞 g e b → 𝒞.affine_section_type g e b) : cone_main_hypothesis := by
  intro g hg
  obtain ⟨M₀, h_continuous_bound, h⟩ := hcone g hg
  refine ⟨M₀, h_continuous_bound, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, b, hθ, hP⟩ := h M hM hdvd
  exact ⟨𝒞, b, hθ, cone_witt_cond 𝒞 g _ b (by omega) hP⟩

end bounded_height_framework_2.gaussian_theta_transformations
