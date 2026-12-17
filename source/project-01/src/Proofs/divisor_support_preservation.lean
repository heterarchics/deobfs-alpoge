import Proofs.weighted_normal_form

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework_2.weighted_degree_support

theorem divisor_support_preservation_proof : divisor_support_preservation_weighted_degree_support_2 := by
  intro σ K _ S F R hR hRS h_ring
  obtain ⟨G, rfl⟩ := h_ring
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

end bounded_height_framework_2.weighted_degree_support
