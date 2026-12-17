module

public import Proofs.regular_representation_galois
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace spectral_character_approximation.galois_trace_artin

theorem trace_decomposition_galois_trace_artin {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (f : X →ₗ[ℂ] X) (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    LinearMap.trace ℂ X f =
      LinearMap.trace ℂ U (f.restrict hU) + LinearMap.trace ℂ (X ⧸ U) (U.mapQ U f hU) := by
  classical
  let exponent_bound_approximation_framework := Module.Free.chooseBasis ℂ U
  let bQ := Module.Free.chooseBasis ℂ (X ⧸ U)
  let b := exponent_bound_approximation_framework.sumQuot bQ
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ exponent_bound_approximation_framework,
    LinearMap.trace_eq_matrix_trace ℂ bQ]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : f (exponent_bound_approximation_framework i : X) ∈ U := hU _ (exponent_bound_approximation_framework i).2
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_inl]
    rw [Module.Basis.sumQuot_repr_inl_of_mem _ _ _ hi]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_repr_inr]
    rw [← Module.Basis.sumQuot_inr exponent_bound_approximation_framework bQ j, Submodule.mapQ_apply]
    rfl

end spectral_character_approximation.galois_trace_artin
