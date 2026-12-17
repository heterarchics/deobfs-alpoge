module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_independence_specialization
open bounded_height_framework_2.gaussian_theta_transformations.Dual

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem wronskian_append_product_rule {Φ : Type} [Field Φ] {g : ℕ} (l : Φ →+* ℂ) (f₁ f₂ : Φ) (y z : Fin g → Φ)
    (D E : Fin g → Derivation dual_algebraic_closure_Q ℂ ℂ) (hD : ∀ k j, D k (l (z j)) = 0)
    (hE : ∀ k j, E k (l (z j)) = if k = j then 1 else 0) :
    pullback_section_to_ring (f₁ * f₂) (Fin.append y z) l (Fin.append D E) = l f₂ * pullback_section_to_ring f₁ y l D := by
  unfold pullback_section_to_ring
  have hM : (Matrix.of fun k j => (Fin.append D E) k (l (Fin.append y z j))).det =
      (Matrix.of fun k j => D k (l (y j))).det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have hB : (Matrix.of fun k j => (Fin.append D E) k (l (Fin.append y z j))).submatrix
        finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks (Matrix.of fun k j => D k (l (y j))) 0
          (Matrix.of fun k j => E k (l (y j))) 1 := by
      ext (i | i) (j | j) <;>
        simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.one_apply, hD, hE]
    rw [hB, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [hM, map_mul]
  ring

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_independence_specialization
