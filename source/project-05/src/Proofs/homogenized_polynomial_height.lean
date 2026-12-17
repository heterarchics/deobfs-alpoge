module
public import Proofs.kfree_integer_counting

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField

def row_add_scaled (g : ℤ[X]) : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C ((g.coeff i : ℤ) : 𝓞 ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

def homogenized_is_homogeneous_squarefree_value_density_3 : Prop := ∀ g : ℤ[X], (row_add_scaled g).IsHomogeneous (g.natDegree + 1)

def homogenized_squarefree : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (row_add_scaled g))

def bivariate_monomial_embedding : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ c, bounded_height_framework.height_bound_monomial_system.log_house ((row_add_scaled g).coeff c) ≤ B

def homogenized_evaluation_formula : Prop :=
  ∀ (g : ℤ[X]) (a b : ℤ),
    bounded_height_framework.height_bound_framework.eval_two_var_poly (row_add_scaled g) (a : 𝓞 ℚ) (b : 𝓞 ℚ) = ((b * valuation_height_bounds_4.homogenized_polynomial_value g a b : ℤ) : 𝓞 ℚ)

def ring_integer_ideal_norm : Prop :=
  ∀ (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 ℚ)) (a b c : ℤ), IsCoprime a b → c ≠ 0 →
    bounded_height_framework.height_bound_framework.eval_two_var_poly G (a : 𝓞 ℚ) (b : 𝓞 ℚ) = (c : 𝓞 ℚ) →
      bounded_height_framework.height_bound_framework.height_sum_def q G (a : 𝓞 ℚ) (b : 𝓞 ℚ) ≤ Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds c.natAbs)

def rational_height_formula : Prop :=
  ∀ a b : ℤ, IsCoprime a b → b ≠ 0 →
    diophantine_approximation_height_bounds.ht (((a : 𝓞 ℚ) : ℚ) / ((b : 𝓞 ℚ) : ℚ)) = Real.log (max |(a : ℝ)| |(b : ℝ)|)

def ring_of_integers_Q_properties_squarefree_value_density_3_2 : Prop := bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system ℚ = 1 ∧ ∀ b : ℤ, b ≠ 0 → (b : 𝓞 ℚ) ≠ 0

end bounded_height_framework.squarefree_value_density_3
