module

public import Proofs.homogenized_polynomial_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField

namespace bivariate_monomial_embedding

def bivariate_monomial_exponent (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem univariate_to_bivariate_monomial_embedding (g : ℤ[X]) :
    row_add_scaled g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (bivariate_monomial_exponent g.natDegree i) ((g.coeff i : ℤ) : 𝓞 ℚ) := by
  unfold row_add_scaled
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

theorem mvpolynomial_coeff_support (g : ℤ[X]) (c : Fin 2 →₀ ℕ) :
    (row_add_scaled g).coeff c = ((0 : ℤ) : 𝓞 ℚ) ∨ (row_add_scaled g).coeff c = ((g.coeff (c 0) : ℤ) : 𝓞 ℚ) := by
  rw [univariate_to_bivariate_monomial_embedding, MvPolynomial.coeff_sum]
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

theorem height_int_eq_abs (z : ℤ) : bounded_height_framework.height_bound_monomial_system.log_house ((z : 𝓞 ℚ)) = Real.log (max 1 |(z : ℝ)|) := by
  unfold bounded_height_framework.height_bound_monomial_system.log_house
  have : (((z : 𝓞 ℚ)) : ℚ) = (z : ℚ) := rfl
  rw [this, house_intCast, Int.cast_abs]

end bivariate_monomial_embedding

open bivariate_monomial_embedding in
theorem homogenized_coefficient_height_bound_result : bivariate_monomial_embedding := by
  intro g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases mvpolynomial_coeff_support g c with h | h <;> rw [h, height_int_eq_abs]
  · simpa using h0
  · exact hB _

end bounded_height_framework.squarefree_value_density_3
