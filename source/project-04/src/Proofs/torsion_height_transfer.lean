module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open WeierstrassCurve

theorem complex_to_number_field_torsion_transfer : complex_to_number_field_transfer_diophantine_approximation_and_torsion := by
  classical
  intro height_invariance_under_field_embedding C hC F _ _ W p T ρ hΔ hp hp3 hT hρ σ
  let := σ.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hT' : addOrderOf (Affine.Point.map (W' := W) ι T) = p := by
    rw [addOrderOf_injective _ (Affine.Point.map_injective (W' := W) (f := ι)), hT]
  have delta_ne_zero_5 : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    exact (map_ne_zero_iff _ σ.injective).2 hΔ
  have h_ratio_in_oval : division_polynomial_product (W.baseChange ℂ) p (Affine.Point.map (W' := W) ι T) = σ ρ := by
    rw [height_invariance_under_field_embedding F (AlgebraicClosure F) ℂ W ι p T, ← hρ, ι.commutes]
    rfl
  have hj : (W.baseChange ℂ).c₄ ^ 3 / (W.baseChange ℂ).Δ = σ (j_invariant_variant W) := by
    rw [baseChange, map_c₄, map_Δ, j_invariant_variant, map_div₀, map_pow]
    rfl
  have := hC (W.baseChange ℂ) p _ delta_ne_zero_5 hp hp3 hT'
  rwa [hj, h_ratio_in_oval] at this

end valuation_height_bounds_4.diophantine_approximation_and_torsion
