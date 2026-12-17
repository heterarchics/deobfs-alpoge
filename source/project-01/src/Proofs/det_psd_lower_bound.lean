module
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

open Matrix
open scoped MatrixOrder

theorem det_lower_bound_positive_semidefinite {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) : 1 ≤ (1 + P).det := by
  obtain ⟨u, hu⟩ : ∃ u : unitaryGroup n ℝ, u = hP.1.eigenvectorUnitary := ⟨_, rfl⟩
  have hspec : P = (u : Matrix n n ℝ) * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) *
      (star u : Matrix n n ℝ) := by
    rw [hu]; exact hP.1.spectral_theorem
  have hUs : (u : Matrix n n ℝ) * star (u : Matrix n n ℝ) = 1 :=
    Unitary.mul_star_self_of_mem u.2
  have hD : diagonal (fun i => 1 + hP.1.eigenvalues i) =
      1 + diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    rw [← diagonal_one, diagonal_add]; congr 1
  have h1 : 1 + P = (u : Matrix n n ℝ) * diagonal (fun i => 1 + hP.1.eigenvalues i) *
      (star u : Matrix n n ℝ) := by
    rw [hD, mul_add, add_mul, mul_one, hUs, ← hspec]
  rw [h1, det_mul, det_mul, mul_comm (det (u : Matrix n n ℝ)), mul_assoc, ← det_mul,
    hUs, det_one, mul_one, det_diagonal]
  exact Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hP.eigenvalues_nonneg i)

theorem det_monotone_positive_definite {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hB : B.PosDef) (hAB : (A - B).PosSemidef) : B.det ≤ A.det := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hL
  have det_eq_one_2 : B.det = L.det * L.det := by
    rw [hL, det_mul, det_conjTranspose, star_trivial]
  have l_pos : L.det ≠ 0 := by
    intro h0
    have := hB.det_pos
    rw [det_eq_one_2, h0, mul_zero] at this
    exact lt_irrefl _ this
  have h_lo : IsUnit L := (isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr l_pos)
  set M := L⁻¹
  have h_extend_scalars_2 : L * M = 1 := mul_nonsing_inv L ((isUnit_iff_isUnit_det L).mp h_lo)
  have b_mul_m_eq_one : Mᴴ * B * M = 1 := by
    rw [hL, ← mul_assoc, ← conjTranspose_mul, mul_assoc, h_extend_scalars_2, conjTranspose_one, one_mul]
  have hP : (Mᴴ * (A - B) * M).PosSemidef := hAB.conjTranspose_mul_mul_same M
  have h_extra_40 : Mᴴ * A * M = 1 + Mᴴ * (A - B) * M := by
    rw [mul_sub, sub_mul, b_mul_m_eq_one, add_sub_cancel]
  have key := det_lower_bound_positive_semidefinite hP
  rw [← h_extra_40, det_mul, det_mul, det_conjTranspose, star_trivial] at key
  have ps_val_galois : M.det * B.det * M.det = 1 := by
    have := congrArg det b_mul_m_eq_one
    rwa [det_mul, det_mul, det_one, det_conjTranspose, star_trivial] at this
  have hM2 : 0 < M.det * M.det := mul_self_pos.mpr (by
    intro h0; rw [h0, zero_mul, zero_mul] at ps_val_galois; exact zero_ne_one ps_val_galois)
  nlinarith [ps_val_galois, key, hM2]

end bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3
