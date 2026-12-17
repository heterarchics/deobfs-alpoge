import Mathlib
import Proofs.symmetric_matrix_foundation
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {𝕜 : Type} [RCLike 𝕜] {E E' m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']

theorem linear_map_matrix_expansion_symmetric_matrix_foundation_3 [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜)
    (A : Matrix m n 𝕜) : l A = ∑ i, ∑ j, A i j * l (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem analytic_composition_linear_map_symmetric_matrix_foundation_3 [Fintype m] [Fintype n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, AnalyticAt 𝕜 (fun y => f y i j) x) : AnalyticAt 𝕜 (fun y => l (f y)) x := by
  classical
  simp only [fun y => linear_map_matrix_expansion_symmetric_matrix_foundation_3 l (f y)]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hf i j).fun_mul analyticAt_const

theorem fderiv_linear_map_composition [Fintype m] [Fintype n] (l : Matrix m n 𝕜 →ₗ[𝕜] 𝕜) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) x) (z : E) :
    fderiv 𝕜 (fun y => l (f y)) x z = l (matrix_fderiv 𝕜 f x z) := by
  classical
  have h : HasFDerivAt (fun y => ∑ i, ∑ j, f y i j * l (single i j 1))
      (∑ i, ∑ j, l (single i j 1) • fderiv 𝕜 (fun y => f y i j) x) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => (hf i j).hasFDerivAt.mul_const _
  simp only [fun y => linear_map_matrix_expansion_symmetric_matrix_foundation_3 l (f y)]
  rw [h.fderiv, linear_map_matrix_expansion_symmetric_matrix_foundation_3 l (matrix_fderiv 𝕜 f x z)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, matrix_fderiv, of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem submodule_membership_via_dual {K V : Type} [Field K] [AddCommGroup V] [Module K V] (L : Submodule K V) (v : V)
    (h : ∀ l : V →ₗ[K] K, (∀ a ∈ L, l a = 0) → l v = 0) : v ∈ L :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L v).1 fun l hl =>
    h l ((Submodule.mem_dualAnnihilator l).1 hl)

theorem derivative_in_submodule_locally [Fintype m] [Fintype n] (L : Submodule 𝕜 (Matrix m n 𝕜)) {f : E → Matrix m n 𝕜} {x : E}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) x) (c : Matrix m n 𝕜) (h : ∀ᶠ y in 𝓝 x, f y - c ∈ L)
    (z : E) : matrix_fderiv 𝕜 f x z ∈ L := by
  refine submodule_membership_via_dual L _ fun l hl => ?_
  have : (fun y => l (f y)) =ᶠ[𝓝 x] fun _ => l c := h.mono fun y hy => by
    have := hl _ hy
    rwa [map_sub, sub_eq_zero] at this
  rw [← fderiv_linear_map_composition l hf, this.fderiv_eq]
  simp

theorem fderiv_chain_rule_matrix_symmetric_matrix_foundation_3 {f : E → Matrix m n 𝕜} {φ : E' → E} {x : E'}
    (hf : ∀ i j, DifferentiableAt 𝕜 (fun y => f y i j) (φ x)) (hφ : DifferentiableAt 𝕜 φ x) (z : E') :
    matrix_fderiv 𝕜 (fun y => f (φ y)) x z = matrix_fderiv 𝕜 f (φ x) (fderiv 𝕜 φ x z) := by
  ext i j
  simp only [matrix_fderiv, of_apply]
  rw [show (fun y => f (φ y) i j) = (fun y => f y i j) ∘ φ from rfl, fderiv_comp x (hf i j) hφ]
  rfl

theorem fderiv_congr_eventuallyEq {f f' : E → Matrix m n 𝕜} {x : E} (h : ∀ᶠ y in 𝓝 x, f y = f' y) (z : E) :
    matrix_fderiv 𝕜 f x z = matrix_fderiv 𝕜 f' x z := by
  ext i j
  simp only [matrix_fderiv, of_apply]
  rw [Filter.EventuallyEq.fderiv_eq (f := fun y => f' y i j) (h.mono fun y hy => by simp only [hy])]
end

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
