import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem prop_a_holds_reduced_basis_valuation : prop_a_implication_chain := by
  intro hI hM hA hC _ k F _ _ _ _ A B s t u v hs ht hs0 height_of_finite_family_nonneg local_hypothesis hu frame_derivative_formula hsum
  have hv' : v = -(s * u) / t := by
    field_simp
    linear_combination hsum
  refine ⟨u / t, ?_, by field_simp, ?_⟩
  · rw [hI k F] at hu frame_derivative_formula ⊢
    intro P
    by_cases hu0 : u = 0
    · left; simp [hu0]
    have hw0 : u / t ≠ 0 := div_ne_zero hu0 height_of_finite_family_nonneg
    right
    have hsub : (B - A) P = B P - A P := Finsupp.sub_apply B A P
    rw [hsub]
    rcases local_hypothesis P with h | h
    · have cons_le_sum_pairs : v ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsum
        exact hu0 ((mul_eq_zero.mp hsum).resolve_left hs0)
      have hw : u / t = -v / s := by
        rw [hv']; field_simp
      rw [hw, P.valuation_div_subtracts hM (neg_ne_zero.mpr cons_le_sum_pairs) hs0, P.valuation_neg_symmetry hM]
      have := (frame_derivative_formula P).resolve_left cons_le_sum_pairs
      omega
    · rw [P.valuation_div_subtracts hM hu0 height_of_finite_family_nonneg]
      have := (hu P).resolve_left hu0
      omega
  · rw [hv']; field_simp

end bounded_height_framework.reduced_basis_valuation
