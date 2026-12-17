module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

open MvPolynomial Finset

private lemma nat_abs_coeff_sum_over_support_polynomial_coefficient_valuation_bounds {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : P.support ⊆ s) : poly_coefficient_sum P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold poly_coefficient_sum
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private lemma nat_abs_coeff_sum_zero {σ : Type} : poly_coefficient_sum (0 : MvPolynomial σ ℤ) = 0 := by
  simp [poly_coefficient_sum]

private lemma nat_abs_coeff_sum_triangle_ineq_polynomial_coefficient_valuation_bounds {σ : Type} (P Q : MvPolynomial σ ℤ) :
    poly_coefficient_sum (P + Q) ≤ poly_coefficient_sum P + poly_coefficient_sum Q := by
  classical
  rw [nat_abs_coeff_sum_over_support_polynomial_coefficient_valuation_bounds (P + Q) (P.support ∪ Q.support) support_add,
    nat_abs_coeff_sum_over_support_polynomial_coefficient_valuation_bounds P _ subset_union_left,
    nat_abs_coeff_sum_over_support_polynomial_coefficient_valuation_bounds Q _ subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma nat_abs_coeff_sum_finite_sum_ineq {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    poly_coefficient_sum (∑ i ∈ s, P i) ≤ ∑ i ∈ s, poly_coefficient_sum (P i) :=
  Finset.le_sum_of_subadditive poly_coefficient_sum nat_abs_coeff_sum_zero.le nat_abs_coeff_sum_triangle_ineq_polynomial_coefficient_valuation_bounds s P

private lemma nat_abs_coeff_sum_monomial_polynomial_coefficient_valuation_bounds {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    poly_coefficient_sum (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [poly_coefficient_sum]
  · simp [poly_coefficient_sum, support_monomial, hc, coeff_monomial]

private lemma nat_abs_coeff_sum_submultiplicative {σ : Type} (P Q : MvPolynomial σ ℤ) :
    poly_coefficient_sum (P * Q) ≤ poly_coefficient_sum P * poly_coefficient_sum Q := by
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  rw [hPQ]
  refine (nat_abs_coeff_sum_finite_sum_ineq _ _).trans ?_
  calc ∑ a ∈ P.support, poly_coefficient_sum (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (nat_abs_coeff_sum_finite_sum_ineq _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [nat_abs_coeff_sum_monomial_polynomial_coefficient_valuation_bounds, Int.natAbs_mul]
    _ = poly_coefficient_sum P * poly_coefficient_sum Q := by
        rw [poly_coefficient_sum, poly_coefficient_sum, Finset.sum_mul_sum]

private lemma rename_does_not_increase_valuation {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    poly_coefficient_sum (rename f P) ≤ poly_coefficient_sum P := by
  classical
  have hP : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp_rw [map_sum, rename_monomial]
  rw [hP]
  refine (nat_abs_coeff_sum_finite_sum_ineq _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [nat_abs_coeff_sum_monomial_polynomial_coefficient_valuation_bounds]

theorem distance_structure_main_result : distance_structure_power_of_two_bounds := by
  intro σ τ f
  refine ⟨fun ι s P => nat_abs_coeff_sum_finite_sum_ineq s P, nat_abs_coeff_sum_submultiplicative, rename_does_not_increase_valuation f, fun c => ?_, fun i => ?_⟩
  · rw [← monomial_zero', nat_abs_coeff_sum_monomial_polynomial_coefficient_valuation_bounds]
  · rw [X, nat_abs_coeff_sum_monomial_polynomial_coefficient_valuation_bounds, Int.natAbs_one]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
