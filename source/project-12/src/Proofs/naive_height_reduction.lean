module
public import Proofs.diophantine_height_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain Real Module

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def local_deficiency (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def local_height_weight (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)

def local_point_contribution (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (local_deficiency v x : ℝ) - b * max 0 (local_deficiency v (x - 1) : ℝ) - c * max 0 (-(local_deficiency v x) : ℝ))

def naive_height_function (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), local_point_contribution a b c v x * local_height_weight v) / finrank ℚ F

def minimal_model_at_v_height_valuation_decomposition (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1

def good_reduction_at_v_height_valuation_decomposition (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, minimal_model_at_v_height_valuation_decomposition v (C • W) ∧ v.valuation F (C • W).Δ = 1

def potentially_good_reduction_at_v (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, minimal_model_at_v_height_valuation_decomposition v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1

def reduction_type_at_v (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if good_reduction_at_v_height_valuation_decomposition v W then 0 else if potentially_good_reduction_at_v v W then 1 else 2

def conductor_height_height_valuation_decomposition (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if good_reduction_at_v_height_valuation_decomposition v W then 0 else 1) * local_height_weight v) / finrank ℚ F

def minimal_discriminant_height (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (reduction_type_at_v v W : ℝ) * local_height_weight v) / finrank ℚ F

def minimal_discriminant_valuation (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, minimal_model_at_v_height_valuation_decomposition v (C • W) ∧
    local_deficiency v (C • W).Δ = n}

def discriminant_height (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minimal_discriminant_valuation v W : ℝ) * local_height_weight v) / finrank ℚ F

end bounded_height_framework.height_valuation_decomposition
