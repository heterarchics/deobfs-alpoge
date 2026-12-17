module
public import Proofs.cholesky_quadratic_forms

@[expose] public section

namespace bounded_height_framework.ring_localization_derivation

open Matrix

variable {g : ℕ}

noncomputable def posDef_of_transformed_matrix (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y i.succ 0 * Y 0 j.succ / Y 0 0

private lemma transpose_mul_diagonal_mul_entry {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (i j : Fin n) : (Nᵀ * diagonal d * N) i j = ∑ k, N k i * d k * N k j := by
  rw [mul_apply]
  simp [mul_diagonal]

theorem pos_def_matrix_lower_bound.posDef_of_transformed_matrix {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.PosDef) : (posDef_of_transformed_matrix Y).PosDef := by
  have hsym : ∀ i j, Y j i = Y i j := fun i j => by simpa using hY.isHermitian.apply i j
  have h0 : Y 0 0 ≠ 0 := hY.diag_pos.ne'
  set L : Matrix (Fin (g + 1)) (Fin g) ℝ := of fun k j =>
    (Fin.cons (-Y 0 j.succ / Y 0 0) (fun i : Fin g => if i = j then (1 : ℝ) else 0) : Fin (g + 1) → ℝ) k
    with hessian_def
  have hinj : Function.Injective L.mulVec := by
    intro x y h
    funext i
    simpa [hessian_def, mulVec, dotProduct] using congrFun h i.succ
  have hL : bounded_height_framework.ring_localization_derivation.posDef_of_transformed_matrix Y = Lᴴ * Y * L := by
    ext i j
    simp only [bounded_height_framework.ring_localization_derivation.posDef_of_transformed_matrix, conjTranspose_eq_transpose_of_trivial, mul_apply, transpose_apply, hessian_def, of_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [hsym 0 i.succ]
    field_simp
    ring
  rw [hL]
  exact hY.conjTranspose_mul_mul_same hinj
theorem satisfies_cholesky_decomposition.property_from_transformed {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.IsSymm) (h0 : 0 < Y 0 0)
    (hS : satisfies_cholesky_decomposition (posDef_of_transformed_matrix Y)) (hr : ∀ j : Fin g, |Y 0 j.succ| ≤ Y 0 0 / 2)
    (hl : ∀ hg : 0 < g, Y 0 0 ≤ 2 * posDef_of_transformed_matrix Y ⟨0, hg⟩ ⟨0, hg⟩) : satisfies_cholesky_decomposition Y := by
  have hsym : ∀ i j, Y j i = Y i j := hY.apply
  have k_nonneg : Y 0 0 ≠ 0 := h0.ne'
  obtain ⟨N', d', h1, h2, h3, h4, h5, hS'⟩ := hS
  have symmetrize_matrix_entries : ∀ i j, posDef_of_transformed_matrix Y i j = ∑ k, N' k i * d' k * N' k j := fun i j => by
    rw [hS', transpose_mul_diagonal_mul_entry]
  refine ⟨of (Fin.cons (Fin.cons 1 fun j => Y 0 j.succ / Y 0 0) fun i => Fin.cons 0 (N' i) :
    Fin (g + 1) → Fin (g + 1) → ℝ), Fin.cons (Y 0 0) d', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases <;> simp [h1]
  · intro i j hij
    cases i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero j)
    | succ i =>
      cases j using Fin.cases with
      | zero => simp
      | succ j => simpa using h2 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j =>
        simp only [of_apply, Fin.cons_zero, Fin.cons_succ]
        rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
        linarith [hr j]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j => simpa using h3 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases <;> simp [h0, h4]
  · intro i j hij
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have hg : 0 < g := j.pos
        have hj : j = ⟨0, hg⟩ := Fin.ext (by simpa using hij.symm)
        subst hj
        have hd : posDef_of_transformed_matrix Y ⟨0, hg⟩ ⟨0, hg⟩ = d' ⟨0, hg⟩ := by
          rw [symmetrize_matrix_entries, Finset.sum_eq_single ⟨0, hg⟩]
          · simp [h1]
          · intro k _ hk
            have hk' : (⟨0, hg⟩ : Fin g) < k := by
              rw [Fin.lt_def]
              exact Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
            simp [h2 k _ hk']
          · simp
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hd]
        exact hl hg
      | succ i => simpa using h5 i j (by simpa using hij)
  · ext i j
    rw [transpose_mul_diagonal_mul_entry, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
        field_simp
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
        rw [hsym]
        field_simp
      | succ j =>
        simp only [of_apply, Fin.cons_zero, Fin.cons_succ, ← symmetrize_matrix_entries, posDef_of_transformed_matrix]
        rw [hsym i.succ 0]
        field_simp
        ring

end bounded_height_framework.ring_localization_derivation
