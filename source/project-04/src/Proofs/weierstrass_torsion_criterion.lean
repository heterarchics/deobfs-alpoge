module
public import Proofs.galois_action_matrix_rep

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

theorem weierstrass_curve_extra_torsion_criterion {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W} (he : full_p_torsion_embedding W p e)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (pred_trace : J.trace = 0) (left_kernel_of_one_minus_eps : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0)
    (h : ∀ g ∈ (galois_to_gl_hom_j_invariant_torsion he).range, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g ∨ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * g)) :
    supersingular_reduction_condition W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [trace_transpose]; exact pred_trace, fun a => by rw [det_transpose]; exact left_kernel_of_one_minus_eps a⟩,
    fun σ => ?_⟩
  have key : ∀ a b, galois_action_morphism_group W σ (e a) = e b →
      b = (galois_to_gl_hom_j_invariant_torsion he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ a := fun a b hab =>
    he.1 (hab.symm.trans (galois_action_gl_matrix_eq he σ a))
  rcases h _ (MonoidHom.mem_range.mpr ⟨σ, rfl⟩) with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, galois_action_gl_matrix_eq he, mulVec_mulVec, hc,
      ← mulVec_mulVec]
    simp
  · refine ⟨-1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, galois_action_gl_matrix_eq he, mulVec_mulVec, hc,
      neg_mulVec, ← mulVec_mulVec, map_neg]
    simp

end valuation_height_bounds_4.entropy_structure
