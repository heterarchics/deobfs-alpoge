import Proofs.geometric_height_conjecture

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def pair_height_function : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ

def geometric_setup_structure.height_ratio_via_pullback (Φ : geometric_setup_structure) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.matrix_split_data E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ nonvanishing_at_points (σ.x.1 ≫ i) s a ∧ nonvanishing_at_points (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)

def uniform_approximation_property_field_extension_valuation (γ n : ℕ) (h : pair_height_function) : Prop := ∃ (Φ : geometric_setup_structure) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), integral_closeness_condition Φ.π Φ.log_of_bounded ∧
    Φ.finite_rational_points (n - 1) ∧ 0 < k ∧ good_frame_structure_algebraic_number_theory_minkowski Φ.log_of_bounded s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus_2 = γ → P.frame_degree = n - 1 → ∃ w, Φ.height_ratio_via_pullback s r k (n - 1) P w ∧ |h F P - w| ≤ c

def Pair.bad_locus {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.exists_good_base_change (l.valuation F).valuationSubring}

def Pair.arithmetic_invariant {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.bad_locus, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F

def finite_bad_locus_property_field_extension_valuation_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.bad_locus.Finite

def bounded_approximation_conjecture : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, uniform_approximation_property_field_extension_valuation γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus_2 = γ → P.frame_degree = n - 1 →
    h F P ≤ (1 + ε) * P.arithmetic_invariant + C

def base_case_approximation_field_extension_valuation : Prop := ∃ h, uniform_approximation_property_field_extension_valuation 0 4 h

end bounded_height_framework.smooth_proper_integral_curve
