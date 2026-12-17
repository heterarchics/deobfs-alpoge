import Proofs.witt_vector_frobenius_product

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction

theorem product_coefficient_identity_main : product_coefficient_identity_witt_vector_frobenius_product := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)),
      witt_vector_product_expression c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobenius_iterate p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobenius_iterate p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.prime_pow_exceeds_modulus_is_zero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, ghost_coeff_zeroth_is_one hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, witt_product_range, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact ghost_inverse_pair_mod_p hc (proj_zero_on_disjoint K) (h.nil β i) _

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
