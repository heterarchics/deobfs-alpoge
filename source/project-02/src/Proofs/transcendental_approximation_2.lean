import Proofs.height_bound_conjecture_3

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open CategoryTheory AlgebraicGeometry NumberField KaehlerDifferential smooth_proper_integral_curve

def transcendental_approximation_main : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (v : AbsoluteValue F ℝ)
  (O : ValuationSubring F) (ν : ℕ) (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ →
  (∀ a, a ∈ O ↔ v a ≤ 1) → bounded_formally_smooth_locus C O ν t i → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (section_ring_hom t a) = algebraMap F C.field a) ∧ ∀ (U : 𝒳 → 𝒳.Opens) (θ : 𝒳 → Ω[𝒳.functionField⁄Base t])
      (x : 𝒳.functionField), (∀ y, y ∈ U y ∧ derivation_condition_on_open t (U y) (θ y)) → Transcendental F (e x) →
        ∃ u : 𝒳 → 𝒳.functionField, (∀ y, θ y ≠ 0 ∧ D (Base t) _ x = u y • θ y) ∧ ∀ (m : ℕ) (s : 𝒳.functionField),
          e s • omega_tprod F m (D F _ (e x)) ∈ C.submodule_infimum_outside_set ∅ m ∧ valuation_subring_condition_field_extension_valuation (e s • omega_tprod F m (D F _ (e x))) v ↔
            ∀ y, s * u y ^ m ∈ degree_submodule (U y)

end bounded_height_framework.scheme_height_bounds
