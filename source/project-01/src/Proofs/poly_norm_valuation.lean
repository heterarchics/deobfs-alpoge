module
public import Proofs.polynomial_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure.conditions

open MvPolynomial

namespace prod_predicate_from_mul

theorem poly_coefficient_norm_of_one_eq_one {σ : Type} : sum_abs_coeffs_bounded_complexity_framework (1 : MvPolynomial σ ℤ) = 1 := by
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_one]
  simp

theorem one_has_property {σ : Type} : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := (poly_coefficient_norm_of_one_eq_one (σ := σ)).le
  simp only [sum_abs_coeffs_bounded_complexity_framework] at h
  exact h

theorem coeff_bound_mul_coefficient_bound_shift (hM : coefficient_nat_abs_sum_bounds) {σ : Type} {P Q : MvPolynomial σ ℤ} {g h : ℕ}
    (hP : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions g P) (hQ : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions h Q) :
    bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions (g + h) (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have hPQ : sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := hM P Q
  have hP2 : sum_abs_coeffs_bounded_complexity_framework P ≤ 2 ^ g := hP.2
  have card_lower_bound_3 : sum_abs_coeffs_bounded_complexity_framework Q ≤ 2 ^ h := hQ.2
  show sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ 2 ^ (g + h)
  rw [pow_add]
  exact hPQ.trans (Nat.mul_le_mul hP2 card_lower_bound_3)

end prod_predicate_from_mul

open prod_predicate_from_mul in
theorem opaque_hypothesis_implies_height_product_bound : coefficient_nat_abs_sum_bounds → toroidal_norm_invariance := by
  intro hM ι σ s f g hs
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_has_property (σ := σ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact coeff_bound_mul_coefficient_bound_shift hM (hs i (Finset.mem_insert_self i s))
      (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

end bounded_height_framework_2.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure.conditions
