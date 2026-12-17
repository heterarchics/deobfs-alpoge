module
public import Proofs.gaussian_theta_transformations_11

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

private lemma identity_matrix_map_cast_eq_from_blocks (g : ℕ) :
    (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.cast : ℤ → ℂ) =
      fromBlocks 1 0 0 1 := by
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.fromBlocks_one]

theorem identity_fixes_period_matrix_proof : identity_fixes_period_matrix := by
  intro g τ
  rw [numerator_block, denominator_block, identity_matrix_map_cast_eq_from_blocks, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

end bounded_height_framework_2.gaussian_theta_transformations

