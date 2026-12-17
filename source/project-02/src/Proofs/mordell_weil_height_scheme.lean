import Proofs.jacobian_formally_unramified

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain smooth_proper_integral_curve

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

def bounded_formally_smooth_locus (O : ValuationSubring F) (ν : ℕ) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳) : Prop := IsProper t ∧ GeometricallyReduced t ∧
  IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ (∀ y, ∃ U θ, y ∈ U ∧ derivation_condition_on_open t U θ) ∧
  ∀ (k : Type) [Field k] (s : Spec (.of k) ⟶ Spec (.of O)), {p : Spec (.of k) ⟶ 𝒳 | p ≫ t = s ∧
    ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth}.encard ≤ ν

def exists_bounded_formally_smooth_model (O : ValuationSubring F) (ν : ℕ) : Prop :=
  ∃ (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), bounded_formally_smooth_locus C O ν t i

def mordell_weil_height_bound [NumberField F] (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (t : C.field) (s : Fin n → C.field)
  (γ : InfinitePlace F → Matrix (Fin n) (Fin n) F) (γ' : FinitePlace F → Matrix (Fin n) (Fin n) F),
  Transcendental F t → LinearIndependent F s →
  Submodule.span F (.range fun j => s j • omega_tprod F m (D F _ t)) = C.submodule_infimum_outside_set ∅ m →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → C.top_val σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, valuation_subring_condition_field_extension_valuation ((∑ j, γ' v i j • s j) • omega_tprod F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace F, Real.log (v (γ' v).det) ≤ h

def mordell_weil_main_estimate_scheme_height_bounds_3 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ, ∀ (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : smooth_proper_integral_curve F) (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d → C.genus_2 = g →
  scheme_pullback_condition p → C.good_outside_finset S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, exists_bounded_formally_smooth_model C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    mordell_weil_height_bound C' m (finrank F E * (m ^ 2 / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A))

end bounded_height_framework.scheme_height_bounds
