import Proofs.nodal_family_adele_norms

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain smooth_proper_integral_curve IsLocalRing

def holds_for_all_ultraproducts (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (_ : smooth_proper_integral_curve F)
    (C' : smooth_proper_integral_curve E) {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : smooth_proper_integral_curve F)
    (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    scheme_pullback_condition p → P C C' f i

def genus_rank_formula : Prop := holds_for_all_ultraproducts fun {_ E} _ _ _ _ _ C C' _ f i => full_reduction_structure_axioms C' f i → 2 ≤ C.genus_2 →
  finrank (𝓞 E) (differential_submodule C' f i 1) = C.genus_2 ∧ ∀ m ≥ 2, finrank (𝓞 E) (differential_submodule C' f i m) = (2 * m - 1) * (C.genus_2 - 1)

def pullback_proper_flat_smooth_char : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : smooth_proper_integral_curve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), full_reduction_structure_axioms C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ etale_quadric_lift (Limits.pullback.snd f o) y 0

def height_bound_property_extended_scheme_height_properties (g d : ℕ) (ε A : ℝ) : Prop := holds_for_all_ultraproducts fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.genus_2 = g →
  patching_data_valuation_ring_core C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → differential_submodule C' f i 1) (ξ₂ : Fin n₂ → differential_submodule C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), base_change_fiber_data C' f i 1 ξ₁ s₁ t₁ → base_change_fiber_data C' f i 2 ξ₂ s₂ t₂ →
  κ = arithmetic_log_ratio C' 2 ξ₂ s₂ t₂ / finrank F E - arithmetic_log_ratio C' 2 ξ₁ s₁ t₁ / finrank F E → δ = weighted_log_norm_sum_extended_scheme_height_properties f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | scale_selection C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * scale_selection C l)).toNat * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : scale_selection C l ≠ 0), N l) + A ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : scale_selection C l ≠ 0), (power_ring_hom C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : scale_selection C l ≠ 0), ((2 * g + 1) / (g - 1) * power_ring_hom C l + ε) * N l + A

def weak_weight_structure : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A, height_bound_property_extended_scheme_height_properties g d ε A

def bounded_family_of_curves : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → smooth_proper_integral_curve F), ∀ C : smooth_proper_integral_curve F, C.genus_2 = g → (∀ l, scale_selection C l ≠ 0 → fiber_multiplicity_lower_bound_exists C l m) →
    ∃ j, C.is_isomorphic (T j)

def graded_index_type : Prop := ∀ m : ℕ, ∃ (C : smooth_proper_integral_curve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus_2 ∧ scale_selection C l ≠ 0 ∧
  fiber_multiplicity_lower_bound_exists C l m

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
