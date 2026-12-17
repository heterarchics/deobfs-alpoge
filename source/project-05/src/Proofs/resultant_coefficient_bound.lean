module

public import Proofs.resultant_height_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField

namespace multivariate_polynomial_homogenization

variable {F : Type} [Field F]

def bivariate_monomial_exponent (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem mvpolynomial_expansion (g : (𝓞 F)[X]) :
    homogenize_polynomial_squarefree_value_density_3 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (bivariate_monomial_exponent g.natDegree i) (g.coeff i) := by
  unfold homogenize_polynomial_squarefree_value_density_3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one]
  congr 1
  · congr 1
    ext j
    fin_cases j
    · simp [bivariate_monomial_exponent]
    · simp [bivariate_monomial_exponent]
      omega
  · exact mul_one _

theorem mvpolynomial_coeff_support (g : (𝓞 F)[X]) (c : Fin 2 →₀ ℕ) :
    (homogenize_polynomial_squarefree_value_density_3 g).coeff c = 0 ∨ (homogenize_polynomial_squarefree_value_density_3 g).coeff c = g.coeff (c 0) := by
  rw [mvpolynomial_expansion, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (c 0)]
  · by_cases h : bivariate_monomial_exponent g.natDegree (c 0) = c
    · simp [h]
    · simp [h]
  · intro b _ hb
    split_ifs with h
    · exfalso
      apply hb
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa [bivariate_monomial_exponent] using this
    · rfl
  · intro h
    have : g.natDegree < c 0 := by simpa using h
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]

theorem log_house_zero [NumberField F] : bounded_height_framework.height_bound_monomial_system.log_house (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [bounded_height_framework.height_bound_monomial_system.log_house, h]

end multivariate_polynomial_homogenization

open multivariate_polynomial_homogenization in
theorem resultant_coefficient_bound_squarefree_value_density_3 : multivariate_polynomial_homogenization := by
  intro F _ _ g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases mvpolynomial_coeff_support g c with h | h <;> rw [h]
  · rw [log_house_zero]
    exact h0
  · exact hB _

end bounded_height_framework.squarefree_value_density_3
