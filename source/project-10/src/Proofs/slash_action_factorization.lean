module
public import Proofs.diag_matrix_gl2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem slash_action_factorization {N p : ℕ} [NeZero p] (g : ℍ → ℂ)
    (hg : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) {δ : SL(2, ℤ)} (h_delta_in_p : (p : ℤ) ∣ δ 0 1)
    (h_delta_bound_4 : (N : ℤ) ∣ δ 1 0) :
    (g ∣[(2 : ℤ)] diag_matrix_gl2 p) ∣[(2 : ℤ)] δ = g ∣[(2 : ℤ)] diag_matrix_gl2 p := by
  obtain ⟨b, hb⟩ := h_delta_in_p
  obtain ⟨c, hc⟩ := h_delta_bound_4
  have det_bound_divisibility := δ.det_coe
  rw [Matrix.det_fin_two, hb, hc] at det_bound_divisibility
  obtain ⟨δ', h_val_bound_6, height_zero_one_bound, eval_sum_result, hd_one_one⟩ : ∃ δ' : SL(2, ℤ), δ' 0 0 = δ 0 0 ∧ δ' 0 1 = b ∧
      δ' 1 0 = p * N * c ∧ δ' 1 1 = δ 1 1 :=
    ⟨⟨!![δ 0 0, b; p * N * c, δ 1 1], by rw [Matrix.det_fin_two_of]; linear_combination det_bound_divisibility⟩,
      rfl, rfl, rfl, rfl⟩
  have hmem : δ' ∈ Gamma0 (p * N) := by
    rw [Gamma0_mem, eval_sum_result]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c, by push_cast; ring⟩
  have h_matrix_def : diag_matrix_gl2 p * (δ : GL (Fin 2) ℝ) = (δ' : GL (Fin 2) ℝ) * diag_matrix_gl2 p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag_matrix_eq_one_p, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, h_val_bound_6, height_zero_one_bound, eval_sum_result, hd_one_one,
        Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, h_matrix_def, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hg δ' hmem]

end valuation_height_bounds_4
