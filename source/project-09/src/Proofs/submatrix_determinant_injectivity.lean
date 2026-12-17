import Proofs.growth_tower_bounds

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings

namespace submatrix_determinant_properties

variable {μ ν F : Type} [Field F]

theorem submatrix_det_nonzero_implies_injective_rows {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective a := by
  intro i j hij
  by_contra kernel_nonzero
  exact h (Matrix.det_zero_of_row_eq kernel_nonzero (by ext k; simp [hij]))

theorem submatrix_det_nonzero_implies_injective_cols {r : ℕ} (M : Matrix μ ν F) (a : Fin r → μ) (b : Fin r → ν)
    (h : (M.submatrix a b).det ≠ 0) : Function.Injective b := by
  intro i j hij
  by_contra kernel_nonzero
  exact h (Matrix.det_zero_of_column_eq kernel_nonzero (by intro k; simp [hij]))

theorem submatrix_det_cofactor_expansion {r : ℕ} (M : Matrix μ ν F) (i : μ) (a : Fin r → μ) (c : Fin (r + 1) → ν) :
    (M.submatrix (Fin.cons i a) c).det =
      ∑ k, M i (c k) * ((-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrows : (Fin.cons i a : Fin (r + 1) → μ) ∘ Fin.succ = a := funext fun k => Fin.cons_succ _ _ _
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Matrix.submatrix_submatrix, hrows]
  ring

end submatrix_determinant_properties

open submatrix_determinant_properties in
theorem submatrix_injective_pair_alias : submatrix_determinant_properties := by
  classical
  intro μ ν F _ _ _ M hcard
  let Q : ℕ → Prop := fun n => ∃ (a : Fin n → μ) (b : Fin n → ν), (M.submatrix a b).det ≠ 0
  have h_log_height_nonneg : Q 0 := ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_isEmpty]⟩
  set r := Nat.findGreatest Q (Fintype.card μ) with hr
  have r_le_bound : r ≤ Fintype.card μ := Nat.findGreatest_le _
  obtain ⟨a, b, hab⟩ : Q r := Nat.findGreatest_spec (Nat.zero_le _) h_log_height_nonneg
  have hmax : ∀ (a' : Fin (r + 1) → μ) (b' : Fin (r + 1) → ν), (M.submatrix a' b').det = 0 := by
    intro a' b'
    by_contra kernel_nonzero
    have hle : r + 1 ≤ Fintype.card μ := by
      simpa using Fintype.card_le_of_injective a' (submatrix_det_nonzero_implies_injective_rows M a' b' kernel_nonzero)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hle ⟨a', b', kernel_nonzero⟩
  have hb := submatrix_det_nonzero_implies_injective_cols M a b hab
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ ring_int_embedding, ring_int_embedding ∉ Set.range b := by
    by_contra h
    push Not at h
    have : Fintype.card ν ≤ r := by simpa using Fintype.card_le_of_surjective b fun j => h j
    omega
  set c : Fin (r + 1) → ν := Fin.cons ring_int_embedding b with h_c_def_3
  have hc : Function.Injective c := Fin.cons_injective_iff.2 ⟨hj0, hb⟩
  set w : Fin (r + 1) → F := fun k => (-1) ^ (k : ℕ) * (M.submatrix a (c ∘ k.succAbove)).det with h_w_def
  set u : ν → F := fun j => ∑ k, if c k = j then w k else 0 with hu_def
  have hu : ∀ k, u (c k) = w k := by intro k; simp [hu_def, hc.eq_iff]
  refine ⟨r, u, r_le_bound, ?_, ?_, ?_⟩
  · intro h0
    have hcols : c ∘ Fin.succ = b := funext fun k => by simp [h_c_def_3]
    have h1 := hu 0
    rw [h0] at h1
    apply hab
    simpa [h_w_def, hcols] using h1.symm
  · ext i
    have exp_nilpotent_intertiner := submatrix_det_cofactor_expansion M i a c
    rw [hmax] at exp_nilpotent_intertiner
    simp only [Matrix.mulVec, dotProduct, hu_def, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ exp_nilpotent_intertiner.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_ite, h_w_def]
  · intro j
    by_cases hj : ∃ k, c k = j
    · obtain ⟨k, rfl⟩ := hj
      right
      refine ⟨a, c ∘ k.succAbove, ?_⟩
      rw [hu k]
      rcases neg_one_pow_eq_or F (k : ℕ) with h | h <;> simp [h_w_def, h]
    · left
      push Not at hj
      simp [hu_def, hj]

end bounded_height_framework.decomposition_data_divisor_weight_renamings
