import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree.matrix_det_valuation_bounds

open Matrix

variable {k J : Type} {r : ℕ}

theorem norm_sum_le_sup [Field k] {ι : Type} {v : AbsoluteValue k ℝ} (frame_derivative_formula : IsNonarchimedean v) (s : Finset ι)
    (f : ι → k) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun x => v x ≤ M) (fun a b ha hb => (frame_derivative_formula a b).trans (max_le ha hb))
    (by simpa using hM) h

theorem operator_norm_det_supremum [Field k] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) :
    top_determinant_sup v A 1 = ⨆ σ : Fin r → J, v (A.submatrix id σ).det := by
  simp [top_determinant_sup]

theorem submatrix_det_bound_matrix_det_valuation_bounds [Field k] [Finite J] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k)
    (σ : Fin r → J) :
    v (A.submatrix id σ).det ≤ top_determinant_sup v A 1 := by
  rw [operator_norm_det_supremum]
  exact le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    (Set.finite_range _).bddAbove σ

theorem submatrix_update_col_eq [Field k] (A : Matrix (Fin r) J k) (σ : Fin r → J) (i : Fin r) (j : J) :
    (A.submatrix id σ).updateCol i (fun l => A l j) = A.submatrix id (Function.update σ i j) := by
  ext l m
  by_cases h : m = i
  · subst h
    simp
  · simp [Matrix.updateCol_ne h, Function.update_of_ne h]

theorem matrix_vec_mul_expand [Field k] [Fintype J] (A : Matrix (Fin r) J k) (c : J → k) :
    A *ᵥ c = ∑ j, c j • fun l => A l j := by
  ext l
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem det_update_col_expand [Field k] [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (i : Fin r) (c : J → k) :
    ((A.submatrix id σ).updateCol i (A *ᵥ c)).det =
      ∑ j, c j * (A.submatrix id (Function.update σ i j)).det := by
  rw [← Matrix.cramer_apply, matrix_vec_mul_expand, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply,
    submatrix_update_col_eq]

theorem submatrix_vec_mul_eq [Field k] [Fintype J] [DecidableEq J] (A : Matrix (Fin r) J k)
    (σ : Fin r → J) (x : Fin r → k) :
    A *ᵥ (fun j => ∑ m, if σ m = j then x m else 0) = A.submatrix id σ *ᵥ x := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

end bounded_height_framework.scheme_height_bounds.binary_tree.matrix_det_valuation_bounds

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Matrix matrix_det_valuation_bounds

theorem loc_main_theorem_instance : main_implication_10 := by
  intro _ k J _ _ r v A ω frame_derivative_formula _ hpos y
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩ σ i
    rw [det_update_col_expand]
    refine norm_sum_le_sup frame_derivative_formula _ _ hpos.le fun j _ => ?_
    rw [map_mul]
    calc v (c j) * v (A.submatrix id (Function.update σ i j)).det
        ≤ 1 * top_determinant_sup v A 1 := mul_le_mul (hc j) (submatrix_det_bound_matrix_det_valuation_bounds v A _) (v.nonneg _) zero_le_one
      _ = top_determinant_sup v A 1 := one_mul _
  · intro H
    have kernel_nonzero : Nonempty (Fin r → J) := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [operator_norm_det_supremum, Real.iSup_of_isEmpty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨σ, hσ⟩ := exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    rw [← operator_norm_det_supremum] at hσ
    set B := A.submatrix id σ with hB
    have det_bound_divisibility : B.det ≠ 0 := v.pos_iff.mp (hσ ▸ hpos)
    set x : Fin r → k := (B.det)⁻¹ • B.cramer y with hx
    have valuation_ring_hom_prop_2 : ∀ m, v (x m) ≤ 1 := fun m => by
      rw [hx, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Matrix.cramer_apply, hσ,
        inv_mul_le_iff₀ hpos, mul_one]
      exact H σ m
    refine ⟨fun j => ∑ m, if σ m = j then x m else 0, fun j => ?_, ?_⟩
    · refine norm_sum_le_sup frame_derivative_formula _ _ zero_le_one fun m _ => ?_
      split_ifs
      · exact valuation_ring_hom_prop_2 m
      · simp
    · rw [submatrix_vec_mul_eq, ← hB, hx, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
        inv_mul_cancel₀ det_bound_divisibility, one_smul]

end bounded_height_framework.scheme_height_bounds.binary_tree
