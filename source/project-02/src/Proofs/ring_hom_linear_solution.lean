import Proofs.derivation_height_bundle
import Proofs.valuation_conductor_properties

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle
namespace minpoly_height_bound_property

open MvPolynomial Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.matrix_reduction_step

theorem ring_hom_preserves_linear_solution {σ F : Type} [Fintype σ] [Field F] [CharZero F] (φ : F →+* F)
    (P : MvPolynomial (σ ⊕ Unit) ℤ) (c r : σ → ℚ) {t t' w w' : F} (ht : φ t = t')
    (h : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t) (pderiv (.inr ()) P) * w = 0)
    (h' : ∑ j, aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inl j) P) * r j +
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * w' = 0)
    (kernel_nonzero : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) ≠ 0) : φ w = w' := by
  have hφ : ∀ Q : MvPolynomial (σ ⊕ Unit) ℤ, φ (aeval (Sum.elim (fun j => (c j : F)) fun _ => t) Q) =
      aeval (Sum.elim (fun j => (c j : F)) fun _ => t') Q := fun Q => by
    rw [valuation_aeval_commutation.ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
    refine congrArg (fun s => aeval s Q) (funext fun i => ?_)
    rcases i with j | u
    · simp
    · simp [ht]
  have h2 := congrArg φ h
  simp only [map_add, map_sum, map_mul, hφ, map_ratCast, map_zero] at h2
  have hd : aeval (Sum.elim (fun j => (c j : F)) fun _ => t') (pderiv (.inr ()) P) * (φ w - w') = 0 := by
    linear_combination h2 - h'
  exact sub_eq_zero.1 ((mul_eq_zero.1 hd).resolve_left kernel_nonzero)


end minpoly_height_bound_property
end bounded_height_framework.height_conjecture_bundle
