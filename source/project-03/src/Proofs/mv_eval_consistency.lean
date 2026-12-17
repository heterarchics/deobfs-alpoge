module
public import Proofs.diophantine_approx_bounds_2

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem multivariate_eval_consistency_instance : multivariate_eval_consistency := by
  intro p _ n r F x y A
  rw [rename_algebra_hom, ev, ev]
  refine (MvPolynomial.aeval_rename _ _ _).trans ?_
  congr 2
  funext v
  simp only [Function.comp_apply, int_to_witt_vector]
  have h : evaluation_point_diophantine_approximation_bounds_3 r F x y (embed_fin2 (r ^ 2 + 1) v.1.1) = ![x, y] v.1.1 := by
    obtain ⟨⟨i, j⟩, boolean_component_weight⟩ := v
    fin_cases i <;> rfl
  exact congrArg (fun t : ℤ => (t : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff v.1.2) h

end bounded_height_framework.diophantine_approximation_bounds_2
