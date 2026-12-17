module
public import Proofs.polynomial_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data

open MvPolynomial

namespace prod_predicate_from_mul

theorem polynomial_coefficient_norm_of_one {σ : Type} : polynomial_coefficient_norm (1 : MvPolynomial σ ℤ) = 1 := by
  unfold polynomial_coefficient_norm
  rw [support_one]
  simp

theorem one_has_property {σ : Type} : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (polynomial_coefficient_norm_of_one (σ := σ)).le
  simp only [polynomial_coefficient_norm] at h
  exact h

theorem product_degree_bound_homogenization_degree_bounds_2 (hM : coefficient_nat_abs_sum_bounds) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g P) (hQ : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent h Q) :
    bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : polynomial_coefficient_norm (P * Q) ≤ polynomial_coefficient_norm P * polynomial_coefficient_norm Q := hM P Q
  have hP2 : polynomial_coefficient_norm P ≤ 2 ^ g := hP.2
  have card_lower_bound_2 : polynomial_coefficient_norm Q ≤ 2 ^ h := hQ.2
  show polynomial_coefficient_norm (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 card_lower_bound_2)

end prod_predicate_from_mul

open prod_predicate_from_mul in
theorem opaque_hypothesis_implies_height_product_bound : coefficient_nat_abs_sum_bounds → toroidal_norm_invariance := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_has_property (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact product_degree_bound_homogenization_degree_bounds_2 hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data
