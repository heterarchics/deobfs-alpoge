module
public import Proofs.field_extension_transfer

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open Matrix MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def matrix_determinant_algebraic_height_bounds_5 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) :
    Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma jacobian_matrix_nullspace_char {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (matrix_determinant_algebraic_height_bounds_5 T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, matrix_determinant_algebraic_height_bounds_5, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma jacobian_det_nonzero_iff_injective {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) →
      (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (matrix_determinant_algebraic_height_bounds_5 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [not_exists, not_and]
  have key := jacobian_matrix_nullspace_char T ρ x
  exact ⟨fun h v boolean_component_weight hM => boolean_component_weight (h v ((key v).1 hM).1 ((key v).1 hM).2),
    fun h v h₁ h₂ => by_contra fun boolean_component_weight => h v boolean_component_weight ((key v).2 ⟨h₁, h₂⟩)⟩

theorem main_result_90 : jacobian_determinant_nonvanishing := by
  classical
  intro ι K F _ _ _ T ρ w x hwx hw hx
  refine ⟨hw, (jacobian_det_nonzero_iff_injective T ρ w).2 fun h => ?_⟩
  exact (jacobian_det_nonzero_iff_injective T ρ x).1 hx.2 (hwx _ h)

end bounded_height_framework.V.algebraic_independence_bounding.Field
