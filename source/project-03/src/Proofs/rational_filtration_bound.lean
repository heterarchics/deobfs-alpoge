module
public import Proofs.cross_derivative_poly
public import Proofs.witt_vector_filtration_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial witt_vector_length_two
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [CharP T p] {Φ : filtered_ring_structure_linear_recurrence_and_polynomial_bounds T} {d : ℕ}

theorem rational_function_filtration_membership {G num den : (witt_vector_length_two p T)[X][Y]} (hG : (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d G)
    (hnum : (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d num) (hden : (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d den) :
    quotient_cross_derivative G num den ∈ (Φ.half_module d).F (3 * p * (d * (d + 1) ^ 2)) 1 := by
  have h_main_bound_3 : ∀ {Q : (witt_vector_length_two p T)[X][Y]}, (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d Q →
      restrict_witt_vector_polynomial Q ^ p ∈ (Φ.half_module d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.half_module d).mem_filtration_monotone ((Φ.half_module d).graded_algebra_pow h.restrict_witt_vector_polynomial.poly_in_finite_set p) le_rfl (by simp)
  have homogeneous_poly_deriv_at_zero : ∀ {Q : (witt_vector_length_two p T)[X][Y]}, (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d Q →
      derivative (restrict_witt_vector_polynomial Q) ^ p ∈ (Φ.half_module d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.half_module d).mem_filtration_monotone ((Φ.half_module d).graded_algebra_pow (filtered_ring_structure_linear_recurrence_and_polynomial_bounds.derivative_preserves_finite_set h.restrict_witt_vector_polynomial.poly_in_finite_set) p) le_rfl
      (by simp)
  have h_ih_result_5 : ∀ {Q : (witt_vector_length_two p T)[X][Y]}, (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d Q →
      cross_derivative_wronskian G Q ∈ (Φ.half_module d).F (2 * p * (d * (d + 1) ^ 2)) 1 := fun h => by
    unfold cross_derivative_wronskian
    refine sub_mem ?_ ?_
    · exact (Φ.half_module d).mem_filtration_monotone ((Φ.half_module d).mul_mem (homogeneous_poly_deriv_at_zero hG) (filtered_ring_structure_linear_recurrence_and_polynomial_bounds.restriction_to_finite_set h.poly_in_finite_set))
        (le_of_eq (by ring)) le_rfl
    · exact (Φ.half_module d).mem_filtration_monotone ((Φ.half_module d).mul_mem (homogeneous_poly_deriv_at_zero h) (filtered_ring_structure_linear_recurrence_and_polynomial_bounds.restriction_to_finite_set hG.poly_in_finite_set))
        (le_of_eq (by ring)) le_rfl
  unfold quotient_cross_derivative
  refine sub_mem ?_ ?_
  · exact (Φ.half_module d).mem_filtration_monotone ((Φ.half_module d).mul_mem (h_ih_result_5 hnum) (h_main_bound_3 hden)) (le_of_eq (by ring)) le_rfl
  · exact (Φ.half_module d).mem_filtration_monotone ((Φ.half_module d).mul_mem (h_ih_result_5 hden) (h_main_bound_3 hnum)) (le_of_eq (by ring)) le_rfl

structure data_structure_linear_recurrence_and_polynomial_bounds_3.data_structure_linear_recurrence_and_polynomial_bounds_2 (D : data_structure_linear_recurrence_and_polynomial_bounds_3 p T) (Φ : filtered_ring_structure_linear_recurrence_and_polynomial_bounds T) (d : ℕ) : Prop where
  G : (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d D.G
  num : (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d D.num
  den : (Φ.lifted_filtration_polynomial_filtration p).data_structure_linear_recurrence_and_polynomial_bounds_2 d D.den
  n : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d (C D.n)
  m : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d (C D.m)
  a : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d (C D.a)
  U : Φ.data_structure_linear_recurrence_and_polynomial_bounds_2 d D.U

theorem data_structure_linear_recurrence_and_polynomial_bounds_3.lattice_element_is_in_module {D : data_structure_linear_recurrence_and_polynomial_bounds_3 p T} (hD : D.data_structure_linear_recurrence_and_polynomial_bounds_2 Φ d) (hG : D.G.Monic) (hm : D.m.Monic) {c : ℤ}
    {B : T[X][Y]} (hB : B ∈ (Φ.half_module d).F c 0) (r : ℕ) :
    D.branch_scalar B r ∈ Φ.F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have radius_bound_3 : ((2 * p - r : ℕ) : ℤ) ≤ 2 * p := by omega
  have h_extra_49 := hD.G.restrict_witt_vector_polynomial
  have hC : (C (D.a ^ (3 * p) * D.n ^ (2 * p - r)) : T[X][Y]) = C D.a ^ (3 * p) * C D.n ^ (2 * p - r) := by
    rw [map_mul, map_pow, map_pow]
  have hM : D.cramer_vector B r * derivative (restrict_witt_vector_polynomial D.G) ∈ (Φ.half_module d).F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
    have h := (Φ.half_module d).mul_mem ((Φ.half_module d).mul_mem ((Φ.half_module d).mul_mem
      ((Φ.half_module d).mul_mem hB (rational_function_filtration_membership hD.G hD.num hD.den)) ((Φ.half_module d).graded_algebra_pow hD.U.poly_in_finite_set p))
      ((Φ.half_module d).mul_mem ((Φ.half_module d).graded_algebra_pow hD.a.poly_in_finite_set (3 * p))
        ((Φ.half_module d).graded_algebra_pow hD.n.poly_in_finite_set (2 * p - r)))) (filtered_ring_structure_linear_recurrence_and_polynomial_bounds.derivative_preserves_finite_set h_extra_49.poly_in_finite_set)
    rw [data_structure_linear_recurrence_and_polynomial_bounds_3.cramer_vector, hC]
    refine (Φ.half_module d).mem_filtration_monotone h ?_ (by simp)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right radius_bound_3 hD0, mul_le_mul_of_nonneg_right hp hD0]
  have lin_diff_eq := h_extra_49.mod_by_monic_preserves_finite_set (map_preserves_monic hG) hM
  have h_deg := (Φ.polynomial_filtration d).coeff_in_base_filtration lin_diff_eq ((restrict_witt_vector_polynomial D.G).natDegree - 1)
  obtain ⟨-, unitary_inverse_product⟩ := hD.m
  have isderm_implies_homogeneity : D.m ∈ (Φ.polynomial_filtration d).F (d * D.m.natDegree) 0 :=
    Φ.monic_filtration_membership d hm fun i _ => by simpa using (unitary_inverse_product 0).2 i
  have hmp : D.m ^ p ∈ (Φ.polynomial_filtration d).F (d * (D.m ^ p).natDegree) 0 := by
    rw [hm.natDegree_pow]
    exact (Φ.polynomial_filtration d).mem_filtration_monotone ((Φ.polynomial_filtration d).graded_algebra_pow isderm_implies_homogeneity p) (le_of_eq (by push_cast; ring)) (by simp)
  exact Φ.coeff_in_base_filtration (Φ.mod_by_monic_stays_in_filtered_set (hm.pow p) hmp h_deg) _

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
