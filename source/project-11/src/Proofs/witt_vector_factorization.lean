import Proofs.homogeneous_poly_witt_factorization

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem witt_vector_factorization_property_holds : witt_vector_factorization_property := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := homogeneous_poly_witt_factorization p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : aeval_witt_vector_polynomial p n F = eval₂Hom
      (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))))
      (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
          (MvPolynomial.map (Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) F) := by
    rw [aeval_witt_vector_polynomial, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have cubic_diophantine_bound_for_helper_fn : aeval_witt_vector_polynomial p n F = ∏ i, witt_vector_pair_product p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [witt_vector_pair_product]
  rw [cubic_diophantine_bound_for_helper_fn]

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
