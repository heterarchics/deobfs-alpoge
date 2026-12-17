module
public import Proofs.derivation_jacobian_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
open MvPolynomial

theorem derivation_jacobian_main_theorem : derivation_jacobian_property := by
  intro ι _ _ T ρ
  refine ⟨fun k => ∑ l, (jacobian_matrix_of_polynomials T ρ).adjugate l k • pderiv (l : ι), fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (jacobian_matrix_of_polynomials T ρ)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (jacobian_matrix_of_polynomials T ρ).adjugate l k • pderiv (l : ι)) (ρ j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [jacobian_matrix_of_polynomials, mul_comm] using h
  · simpa [jacobian_matrix_of_polynomials, mul_comm, hkj, Ne.symm hkj] using h

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
