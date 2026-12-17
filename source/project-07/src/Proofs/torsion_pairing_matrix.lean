module
public import Proofs.torsion_embedding_lattice

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

private lemma zmod_p_two_scalar_mul_zero (a : Fin 2 → ZMod p) : p • a = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma zmod_p_two_basis_decomposition (a : Fin 2 → ZMod p) :
    a = ∑ j, (a j).val • (Pi.single j 1 : Fin 2 → ZMod p) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_one,
    ZMod.natCast_zmod_val, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma isomorphism_commutes_with_basis (h₂ : is_full_p_torsion_embedding W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) (j : Fin 2) :
    e₂ ((torsion_embedding_matrix e₁ e₂ f).mulVec (Pi.single j 1)) = f (e₁ (Pi.single j 1)) := by
  have hp : p • f (e₁ (Pi.single j 1)) = 0 := by
    rw [← map_nsmul, ← map_nsmul, zmod_p_two_scalar_mul_zero, map_zero, map_zero]
  have h : ∃ b, e₂ b = f (e₁ (Pi.single j 1)) := h₂.2 _ hp
  have hcol : (torsion_embedding_matrix e₁ e₂ f).mulVec (Pi.single j 1) = Classical.choose h := by
    funext i
    simp [Matrix.mulVec_single, torsion_embedding_matrix, h]
  rw [hcol, Classical.choose_spec h]

private lemma matrix_determined_by_action_valuation_height_bounds_5_3 (h₂ : is_full_p_torsion_embedding W₂ p e₂)
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ a, e₂ (M.mulVec a) = e₂ (N.mulVec a)) :
    M = N := by
  ext i j
  have := congrFun (h₂.1 (h (Pi.single j 1))) i
  simpa [Matrix.mulVec_single] using this

theorem isomorphism_matrix_commutes (h₂ : is_full_p_torsion_embedding W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (a : Fin 2 → ZMod p) : e₂ ((torsion_embedding_matrix e₁ e₂ f).mulVec a) = f (e₁ a) := by
  rw [zmod_p_two_basis_decomposition a, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, map_sum, map_nsmul, isomorphism_commutes_with_basis h₂]

theorem pairing_vanishes_iff_each_zero (h₂ : is_full_p_torsion_embedding W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) :
    torsion_embedding_matrix e₁ e₂ f = 0 ↔ ∀ a, f (e₁ a) = 0 := by
  constructor
  · intro h a
    rw [← isomorphism_matrix_commutes h₂, h, Matrix.zero_mulVec, map_zero]
  · intro h
    refine matrix_determined_by_action_valuation_height_bounds_5_3 h₂ fun a => ?_
    rw [isomorphism_matrix_commutes h₂, h, Matrix.zero_mulVec, map_zero]

theorem pairing_composition_multiplicative {W₃ : WeierstrassCurve ℂ}
    {e₃ : (Fin 2 → ZMod p) →+ W₃.toAffine.Point}
    (h₂ : is_full_p_torsion_embedding W₂ p e₂) (h₃ : is_full_p_torsion_embedding W₃ p e₃)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (f' : W₂.toAffine.Point →+ W₃.toAffine.Point) :
    torsion_embedding_matrix e₁ e₃ (f'.comp f) = torsion_embedding_matrix e₂ e₃ f' * torsion_embedding_matrix e₁ e₂ f := by
  refine matrix_determined_by_action_valuation_height_bounds_5_3 h₃ fun a => ?_
  rw [← Matrix.mulVec_mulVec, isomorphism_matrix_commutes h₃, isomorphism_matrix_commutes h₃,
    isomorphism_matrix_commutes h₂, AddMonoidHom.comp_apply]

end valuation_height_bounds_4
