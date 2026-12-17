module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_closure_adjoin_properties
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
theorem derivation_valuation_bound_algebraic_closure_adjoin_properties [Algebra dual_algebraic_closure_Q ℂ] {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} {v : Valuation F ℝ≥0}
    {T : Fin g → F} (hT : matrix_submodule_retraction v T) (a : F →ₐ[dual_algebraic_closure_Q] ℂ) (w : Valuation ℂ ℝ≥0) (hw : ∀ y, w (a y) = v y)
    (D : Derivation dual_algebraic_closure_Q ℂ ℂ) (hD : ∀ j, w (D (a (T j))) ≤ 1) (y : F) (hy : v y ≤ 1) : w (D (a y)) ≤ 1 := by
  let _ : Algebra F ℂ := a.toRingHom.toAlgebra
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (x : F) (z : ℂ), x • z = a x * z := fun x z => Algebra.smul_def x z
  have _ : IsScalarTower dual_algebraic_closure_Q F ℂ := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let D' : Derivation dual_algebraic_closure_Q F ℂ := Derivation.mk' (D.toLinearMap ∘ₗ a.toLinearMap) fun x z => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, aeval_scaling_homogeneous_norm_and_integral_dependence]
    exact D.leibniz (a x) (a z)
  obtain ⟨c, hc, h_d_eq_eval⟩ := hT.span y hy
  have key : D (a y) = ∑ i, a (c i) * D (a (T i)) := by
    have h1 := congrArg D'.liftKaehlerDifferential h_d_eq_eval
    simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul, aeval_scaling_homogeneous_norm_and_integral_dependence] at h1
    exact h1
  rw [key]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, hw]
  exact mul_le_one' (hc i) (hD i)

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_closure_adjoin_properties
