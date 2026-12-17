module
public import Proofs.nonzero_divisor_localization

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial
open scoped Nat TensorProduct

theorem nonzero_divisor_base_change {B A : Type} [CommRing B] [CommRing A] [Algebra B A] {x : A}
    {N : ℕ} (H : ∀ (k : Type) [Field k], (N : k) ≠ 0 → (1 : k) ⊗ₜ[ℤ] x ∈ nonZeroDivisors (k ⊗[ℤ] A))
    (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] B) L] [Algebra B L] (S : Submonoid (k ⊗[ℤ] B))
    [IsLocalization S L] (hN : (N : k) ≠ 0)
    (h_alg_indep_basis : ∀ b : B, algebraMap B L b = algebraMap (k ⊗[ℤ] B) L (1 ⊗ₜ b)) :
    (1 : L) ⊗ₜ[B] x ∈ nonZeroDivisors (L ⊗[B] A) := by
  have H₀ := H k hN
  let _ : Algebra B (k ⊗[ℤ] B) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower B (k ⊗[ℤ] B) L := IsScalarTower.of_algebraMap_eq fun b ↦ h_alg_indep_basis b
  have : Module.Flat (k ⊗[ℤ] B) L := IsLocalization.flat L S
  let e₂ : (k ⊗[ℤ] B) ⊗[B] A ≃+* k ⊗[ℤ] A :=
    ((Algebra.TensorProduct.comm B (k ⊗[ℤ] B) A).trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.commRight ℤ B k).symm).trans
        (Algebra.TensorProduct.cancelBaseChange ℤ B B A k))).toRingEquiv.trans
      (Algebra.TensorProduct.comm ℤ A k).toRingEquiv
  have h₂ : ((1 : k ⊗[ℤ] B) ⊗ₜ[B] x) ∈ nonZeroDivisors ((k ⊗[ℤ] B) ⊗[B] A) := by
    refine bounded_height_framework_2.gaussian_theta_transformations.nonZeroDivisors_preserved_under_ring_equiv e₂ ?_
    convert H₀ using 1
    simp [e₂, Algebra.TensorProduct.one_def]
  set g : (k ⊗[ℤ] B) ⊗[B] A := (1 : k ⊗[ℤ] B) ⊗ₜ[B] x
  have hinj : Function.Injective (LinearMap.mulLeft (k ⊗[ℤ] B) g) := fun y z h ↦ by
    have h' : g * (y - z) = 0 := by
      rw [mul_sub, sub_eq_zero]; exact h
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp h₂ _ h')
  have hL := Module.Flat.lTensor_preserves_injective_linearMap (M := L) _ hinj
  have key : ∀ y : L ⊗[k ⊗[ℤ] B] ((k ⊗[ℤ] B) ⊗[B] A),
      (LinearMap.mulLeft (k ⊗[ℤ] B) g).lTensor L y = (1 ⊗ₜ g) * y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c z => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  have h₁ : ((1 : L) ⊗ₜ g) ∈ nonZeroDivisors (L ⊗[k ⊗[ℤ] B] ((k ⊗[ℤ] B) ⊗[B] A)) := by
    rw [mem_nonZeroDivisors_iff_left]
    intro y hy
    apply hL
    rw [map_zero, key, hy]
  let e₁ := Algebra.TensorProduct.cancelBaseChange B (k ⊗[ℤ] B) L L A
  refine bounded_height_framework_2.gaussian_theta_transformations.nonZeroDivisors_preserved_under_ring_equiv e₁.symm.toRingEquiv ?_
  convert h₁ using 1
  show e₁.symm (1 ⊗ₜ x) = _
  simp [e₁, g]

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
