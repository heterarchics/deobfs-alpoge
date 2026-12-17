module
public import Proofs.squarefree_poly_factor

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem witt_product_decomposition_2 : witt_product_decomposition := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := squarefree_homogeneous_factorization p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : witt_aeval_polynomial p n F = eval₂Hom (WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))))
      (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (MvPolynomial.map (Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) F) := by
    rw [witt_aeval_polynomial, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have cubic_diophantine_bound_for_helper_fn : witt_aeval_polynomial p n F = ∏ i, witt_lifted_pair_product p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [witt_lifted_pair_product]
  rw [cubic_diophantine_bound_for_helper_fn]

end bounded_height_framework.diophantine_approximation_bounds_2
