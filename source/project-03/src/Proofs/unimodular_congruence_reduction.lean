module
public import Proofs.posdef_quadratic_minimizer
public import Proofs.bordered_matrix_properties
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace bounded_height_framework.ring_localization_derivation

open Matrix

private theorem congruence_transform_expansion {n : Type*} [Fintype n] (U : Matrix n n ℤ) (Y : Matrix n n ℝ) (i j : n) :
    congruent_transform_matrix U Y i j = ∑ l, (∑ k, (U k i : ℝ) * Y k l) * (U l j : ℝ) := by
  simp [congruent_transform_matrix, mul_apply]

theorem posdef_preserved_under_congruence {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef)
    {U : Matrix n n ℤ} (hU : IsUnit U.det) : (congruent_transform_matrix U Y).PosDef := by
  have det_bound_divisibility : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) U).symm
  have kernel_nonzero : (U.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
    rw [det_bound_divisibility]
    exact Int.cast_ne_zero.mpr hU.ne_zero
  unfold bounded_height_framework.ring_localization_derivation.congruent_transform_matrix
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hY.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero kernel_nonzero)

private theorem swap_perm_diagonal_entry {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (Y : Matrix n n ℝ) (a b : n) :
    congruent_transform_matrix (M * (Equiv.swap a b).permMatrix ℤ) Y a a = congruent_transform_matrix M Y b b := by
  rw [matrix_transform_composition, congruence_transform_expansion]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_eq_iff]

theorem exists_unimodular_reduction {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ satisfies_cholesky_decomposition (congruent_transform_matrix U Y) := by
  induction g with
  | zero =>
    refine ⟨1, by simp, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ g ih =>
    obtain ⟨U₁, hU₁, exists_orthogonal_nilpotent_element⟩ := posdef_minimizer_unimodular_exists hY 0
    have pos_def_preserved : (congruent_transform_matrix U₁ Y).PosDef := posdef_preserved_under_congruence hY hU₁
    obtain ⟨W, hW, h_witness_36⟩ := ih (pos_def_matrix_lower_bound.posDef_of_transformed_matrix pos_def_preserved)
    have h0 : 0 < congruent_transform_matrix U₁ Y 0 0 := pos_def_preserved.diag_pos
    obtain ⟨V, hV, -, h_v, h_bordered_lattice_red, h_bound_53⟩ := bordered_lattice_reduction pos_def_preserved.isHermitian.isSymm h0 W hW
    have hUV : congruent_transform_matrix (U₁ * V) Y = congruent_transform_matrix V (congruent_transform_matrix U₁ Y) := matrix_transform_composition _ _ _
    have h_map_im_eq : (congruent_transform_matrix V (congruent_transform_matrix U₁ Y)).PosDef := posdef_preserved_under_congruence pos_def_preserved hV
    refine ⟨U₁ * V, by rw [det_mul]; exact hU₁.mul hV, ?_⟩
    rw [hUV]
    refine satisfies_cholesky_decomposition.property_from_transformed h_map_im_eq.isHermitian.isSymm (h_v ▸ h0) (h_bound_53 ▸ h_witness_36)
      (fun j => by rw [h_v]; exact h_bordered_lattice_red j) ?_
    intro hg
    have hP : IsUnit (U₁ * V * (Equiv.swap (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)).permMatrix ℤ).det := by
      rw [det_mul, det_mul, det_permutation]
      exact (hU₁.mul hV).mul (Units.isUnit _)
    have hswap := exists_orthogonal_nilpotent_element _ hP
    rw [swap_perm_diagonal_entry, hUV] at hswap
    have hsym := h_map_im_eq.isHermitian.isSymm.apply (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)
    have hr := h_bordered_lattice_red ⟨0, hg⟩
    have hst : posDef_of_transformed_matrix (congruent_transform_matrix V (congruent_transform_matrix U₁ Y)) ⟨0, hg⟩ ⟨0, hg⟩ =
        congruent_transform_matrix V (congruent_transform_matrix U₁ Y) (Fin.succ ⟨0, hg⟩) (Fin.succ ⟨0, hg⟩) -
          congruent_transform_matrix V (congruent_transform_matrix U₁ Y) (Fin.succ ⟨0, hg⟩) 0 * congruent_transform_matrix V (congruent_transform_matrix U₁ Y) 0 (Fin.succ ⟨0, hg⟩) /
            congruent_transform_matrix V (congruent_transform_matrix U₁ Y) 0 0 := rfl
    rw [hst, h_v]
    rw [hsym] at hst ⊢
    set a := congruent_transform_matrix U₁ Y 0 0
    set t := congruent_transform_matrix V (congruent_transform_matrix U₁ Y) 0 (Fin.succ ⟨0, hg⟩)
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
    have h_norm_sq_nonneg : t * t / a ≤ a / 4 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith

end bounded_height_framework.ring_localization_derivation
