import Proofs.lattice_matrix_transfer
import Proofs.block_diag_matrix_ops
set_option autoImplicit false

namespace complex_torus_lattice.P
open Matrix matrix_quadratic_form_bounds block_diag_matrix_ops
theorem block_matrix_reindex_holds : lattice_join_preserves_property := by
  rintro k ι κ _ _ _ _ L L' ⟨g, τ, E, φ, d, s, a, j, c, m⟩ ⟨g', τ', E', φ', d', s', a', j', c', m'⟩
  have z : ∀ (R : Type) [CommRing R] i, integer_matrix_cocycle R (trace_ball (.refl _) (e_anticommutation finSumFinEquiv) (φ i) (φ' i)) = trace_ball _ _ (integer_matrix_cocycle R (φ i)) (integer_matrix_cocycle R (φ' i)) :=
    fun R _ i => blockDiag_map_block_diag_matrix_ops _ _ _ _ Int.cast_zero
  refine ⟨g + g', trace_ball finSumFinEquiv finSumFinEquiv τ τ', trace_ball (.refl _) (.refl _) E E', fun i => trace_ball (.refl _) (e_anticommutation finSumFinEquiv) (φ i) (φ' i),
    by rw [Fintype.card_sum, mul_add, d, d'], sign_of_bool _ s s', by rw [blockDiag_transpose_block_diag_matrix_ops, a, a', blockDiag_neg_x], ?_, fun i => ?_, fun σ => ?_⟩
  · simp only [allOnes_blockDiag (finSumFinEquiv (m := g) (n := g')), ← j, ← j', z, blockDiag_transpose_block_diag_matrix_ops, blockDiag_mul_block_diag_matrix_ops, Fin.sum_univ_eight, blockDiag_add_x]
  · rw [z, blockDiag_sign _ s s', blockDiag_neg_x, blockDiag_mul_block_diag_matrix_ops, c, c', ← blockDiag_mul_block_diag_matrix_ops _ (.refl _)]; rfl
  obtain ⟨⟨u, ⟨w, p, q⟩, r⟩, u', ⟨w', p', q'⟩, r'⟩ := And.intro (m σ) (m' σ)
  exact ⟨trace_ball (e_anticommutation finSumFinEquiv) (e_anticommutation finSumFinEquiv) u u', ⟨_, log_val_sum_bound _ p p', fun N => (blockDiag_map_block_diag_matrix_ops _ _ _ _ rfl).trans
    ((congrArg₂ _ (q N) (q' N)).trans (blockDiag_map_block_diag_matrix_ops _ _ _ _ Int.cast_zero).symm)⟩, fun i => by rw [z, blockDiag_mul_block_diag_matrix_ops, r, r', ← blockDiag_mul_block_diag_matrix_ops _ (.refl _)]; rfl⟩
end complex_torus_lattice.P
