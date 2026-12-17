module
public import Proofs.jacobian_poly_splitting

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework

private theorem sum_complement_finset {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem jacobian_determinant_nonvanishing_claim : jacobian_determinant_nonvanishing_jacobian_criterion_and_polynomial_splitting := by
  intro ι F _ _ _ T ρ x hx det_bound_divisibility
  set M := (jacobian_matrix_of_polynomials T ρ).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← det_bound_divisibility, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sum_complement_finset T _ fun l hl => by simp [w, hl]]
    have tendsto_v := congrFun boolean_component_weight ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, jacobian_matrix_of_polynomials, Matrix.of_apply,
      Pi.zero_apply] at tendsto_v
    rw [← tendsto_v]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine cons_le_sum_pairs (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
