module
public import Proofs.kfree_integer_counting

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField IsDedekindDomain

section Field
variable {F : Type} [Field F] [NumberField F]

def normalized_logarithmic_height (g : (𝓞 F)[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

def homogenize_polynomial_squarefree_value_density_3 (g : (𝓞 F)[X]) : MvPolynomial (Fin 2) (𝓞 F) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

end Field

def separable_root_height_bound_property (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ g : (𝓞 F)[X], g.natDegree = n → (g.map (algebraMap (𝓞 F) F)).Separable → ∀ B : ℝ,
      (∀ i, bounded_height_framework.height_bound_monomial_system.log_house (g.coeff i) ≤ B) → ∀ x : F, aeval x g ≠ 0 →
        ((n : ℝ) - 1 - δ) * diophantine_approximation_height_bounds.ht x ≤ normalized_logarithmic_height g x + ((n : ℝ) - 1 - δ) * A * (bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + B)

def homogeneous_resultant_degree_squarefree_value_density_3_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), (homogenize_polynomial_squarefree_value_density_3 g).IsHomogeneous (g.natDegree + 1)

def homogenize_degree_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), 1 ≤ g.natDegree → (g.map (algebraMap (𝓞 F) F)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) (homogenize_polynomial_squarefree_value_density_3 g))

def multivariate_polynomial_homogenization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (B : ℝ), (∀ i, bounded_height_framework.height_bound_monomial_system.log_house (g.coeff i) ≤ B) →
    ∀ c, bounded_height_framework.height_bound_monomial_system.log_house ((homogenize_polynomial_squarefree_value_density_3 g).coeff c) ≤ B

def resultant_homogenization_identity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 →
    ((bounded_height_framework.height_bound_framework.eval_two_var_poly (homogenize_polynomial_squarefree_value_density_3 g) a b : 𝓞 F) : F) = (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g

def resultant_valuation_height_one : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 → aeval ((a : F) / b) g ≠ 0 →
    bounded_height_framework.height_bound_framework.height_sum_def (g.natDegree + 1) (homogenize_polynomial_squarefree_value_density_3 g) a b ≤ normalized_logarithmic_height g ((a : F) / b)

def algebraic_integer_norm_height_nonneg : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (g : (𝓞 F)[X]) (x : F), 0 ≤ normalized_logarithmic_height g x) ∧ 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
      ∀ x : F, ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b

def exponential_bound_lemmas : Prop :=
  ∀ (n : ℕ) (δ A : ℝ), 2 ≤ n → δ ≤ 1 → 0 ≤ A → separable_poly_log_height_bound n δ A →
    ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
      (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * valuation_height_bounds_4.homogenized_polynomial_value g a b ≠ 0 →
        Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
          (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value g a b).natAbs : ℝ)

end bounded_height_framework.squarefree_value_density_3
