module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def defect_sum {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def vojta_inequality_for_field (F : Type) [Field F] [NumberField F] (f : ℚ[X]) (ε C : ℝ) : Prop :=
  ∀ x : F, aeval x f ≠ 0 → ((f.natDegree : ℝ) - 1 - ε) * ht x ≤ defect_sum f x + C

def main_theorems_and_valuation_conditions (f : ℚ[X]) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → vojta_inequality_for_field F f ε (err (log |(discr F : ℝ)|))

def linear_error_vojta_conjecture : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, main_theorems_and_valuation_conditions f d ε (fun L => A * (1 + L))

def sublinear_error_vojta_conjecture : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, main_theorems_and_valuation_conditions f d ε (fun L => L / d + C)

def abc_conjecture_for_number_field (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + ε) * normalized_varying_places_height x + C

def vojta_for_field (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, vojta_inequality_for_field F f ε C

def homogenized_polynomial_value (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)

def three_ideal_height_bound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * homogenized_polynomial_value f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ)

end valuation_height_bounds_4
