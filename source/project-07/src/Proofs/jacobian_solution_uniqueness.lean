module
public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace jacobian_nonsingularity_vanishing

private theorem jacobian_nonsingular_implies_vanishing {σ ν F : Type} [Fintype σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (w : σ ⊕ ν → F)
    (det_bound_divisibility : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hl : ∀ t, w (.inl t) = 0) (hs : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0) (j : ν) :
    w (.inr j) = 0 := by
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (w ∘ .inr) = 0 := by
    funext i
    have := hs i
    rw [Fintype.sum_sum_type] at this
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility hmul) j

end jacobian_nonsingularity_vanishing

theorem solution_uniqueness_field_lifting_and_implicit_function_3 : solution_uniqueness_field_lifting_and_implicit_function_2 := by
  intro σ ν F _ _ _ _ _ ρ x v v' boolean_component_weight hv'
  funext s l
  rw [← sub_eq_zero]
  have hl : ∀ t, (v s - v' s) (.inl t) = 0 := fun t => by
    simp [Pi.sub_apply, boolean_component_weight.2.2.1 s t, hv'.2.2.1 s t]
  have hs : ∀ i, ∑ l, (v s - v' s) l * aeval x (pderiv l (ρ i)) = 0 := fun i => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, boolean_component_weight.2.2.2 s i, hv'.2.2.2 s i, sub_zero]
  rcases l with t | j
  · exact hl t
  · exact jacobian_nonsingularity_vanishing.jacobian_nonsingular_implies_vanishing ρ x _ boolean_component_weight.2.1 hl hs j

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
