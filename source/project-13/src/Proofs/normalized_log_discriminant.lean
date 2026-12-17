import Proofs.abc_height_conjecture

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField IsDedekindDomain Module

def normalized_log_discriminant_algebraic_number_theory_minkowski (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def height_error_bound (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + normalized_log_discriminant_algebraic_number_theory_minkowski F)

def computable_height_bound_for_all_degrees (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, diophantine_approximation_height_bounds.etale_point_data d (1 / (n + 1)) (A n)

def valuation_sum_height {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end bounded_height_framework.algebraic_number_theory_minkowski
