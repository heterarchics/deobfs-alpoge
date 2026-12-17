module
public import Proofs.matrix_block_valuation_bounds
public import Proofs.submatrix_determinant_selection

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open Matrix Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.submatrix_selection

private theorem matrix_factorization_with_determinant_bound (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]
    [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F)
    (hvol : 0 < height_correction_term_height_correction_bilinear_congruence w A) :
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ defect_quantity w ((Fintype.card κ : ℝ) + 1)) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ height_correction_term_height_correction_bilinear_congruence w A * (w P.det * w R.det) := by
  classical
  let subalg_def_2 : Matrix ι κ F := Matrix.of fun α a => A α (.inl a)
  let matrix_sub : Matrix ι μ F := Matrix.of fun α b => A α (.inr b)
  have hX : Matrix.of A = fromCols subalg_def_2 matrix_sub := by ext α (a | b) <;> rfl
  obtain ⟨g, hg⟩ := exists_nonsingular_submatrix_submatrix_selection w (Matrix.of A) hvol
  have hA : ∀ x, Matrix.of A *ᵥ x = 0 → x = 0 := fun x hx =>
    eq_zero_of_mulVec_eq_zero hg (by ext i; exact congrFun hx (g i))
  have hκ : ∀ y, subalg_def_2 *ᵥ y = 0 → y = 0 := fun y hy => by
    have h0 := hA (Sum.elim y 0) (by rw [hX, fromCols_mulVec_sumElim, hy, mulVec_zero, add_zero])
    funext a
    exact congrFun h0 (.inl a)
  obtain ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩ := injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination subalg_def_2 hκ
  have : Nonempty (κ → ι) := ⟨pair_zero_eq_encode_decode_state⟩
  obtain ⟨f1, hf1⟩ := Finite.exists_max fun f : κ → ι => w (subalg_def_2.submatrix f id).det
  have hM1 : (subalg_def_2.submatrix f1 id).det ≠ 0 := w.pos_iff.mp ((w.pos rational_in_zmultiples_implies_zero).trans_le (hf1 pair_zero_eq_encode_decode_state))
  set P := (subalg_def_2.submatrix f1 id)⁻¹ with h_p_def_4
  have hP : ∀ α a, w ((subalg_def_2 * P) α a) ≤ 1 := max_submatrix_entry_bound w subalg_def_2 f1 hf1 hM1
  have hI1 : (subalg_def_2 * P).submatrix f1 id = 1 := by
    rw [submatrix_mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM1)]
  set C := matrix_sub.submatrix f1 id with h_c_def_3
  set B := matrix_sub - subalg_def_2 * P * C with b_def
  have hB : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have h0 := hA (Sum.elim (-((P * C) *ᵥ x)) x) (by
      rw [hX, fromCols_mulVec_sumElim, mulVec_neg, mulVec_mulVec, neg_add_eq_sub, ← Matrix.mul_assoc,
        ← sub_mulVec]
      exact hx)
    funext b
    exact congrFun h0 (.inr b)
  have hB1 : B.submatrix f1 id = 0 := by
    have hsplit : B.submatrix f1 id = C - (subalg_def_2 * P).submatrix f1 id * C := by
      ext i j
      rfl
    rw [hsplit, hI1, Matrix.one_mul, sub_self]
  obtain ⟨h_witness_32, hf2'⟩ := injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination B hB
  have : Nonempty (μ → ι) := ⟨h_witness_32⟩
  obtain ⟨f2, hf2⟩ := Finite.exists_max fun f : μ → ι => w (B.submatrix f id).det
  have hM2 : (B.submatrix f2 id).det ≠ 0 := w.pos_iff.mp ((w.pos hf2').trans_le (hf2 h_witness_32))
  set R := (B.submatrix f2 id)⁻¹ with r_def
  have hR : ∀ α b, w ((B * R) α b) ≤ 1 := max_submatrix_entry_bound w B f2 hf2 hM2
  have hI2 : (B * R).submatrix f2 id = 1 := by
    rw [submatrix_mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM2)]
  have jac_det_field : (B * R).submatrix f1 id = 0 := by rw [submatrix_mul_assoc, hB1, Matrix.zero_mul]
  have hU : Matrix.of A * fromBlocks P (-(P * C * R)) 0 R = fromCols (subalg_def_2 * P) (B * R) := by
    rw [hX, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, b_def, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc (subalg_def_2 * P) C R, Matrix.mul_assoc subalg_def_2 P (C * R), Matrix.mul_assoc P C R]
    abel_nf
  let c : Matrix μ ι F := selection_matrix_submatrix_selection F f2 - (subalg_def_2 * P).submatrix f2 id * selection_matrix_submatrix_selection F f1
  refine ⟨P, -(P * C * R), R, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro α a
    rw [hU]
    rcases a with a | b
    · exact hP α a
    · exact hR α b
  · intro b α
    have generic_point_eq_2 : ∀ (ν : Type) (f : ν → ι) i, w (selection_matrix_submatrix_selection F f i α) ≤ 1 := fun ν f i => by
      simp only [selection_matrix_submatrix_selection, Matrix.of_apply]
      split_ifs <;> simp
    have ht : ∀ a, w ((subalg_def_2 * P) (f2 b) a * selection_matrix_submatrix_selection F f1 a α) ≤ 1 := fun a => by
      rw [map_mul]
      exact (mul_le_mul (hP _ _) (generic_point_eq_2 _ _ _) (w.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hc : c b α = selection_matrix_submatrix_selection F f2 b α - ∑ a, (subalg_def_2 * P) (f2 b) a * selection_matrix_submatrix_selection F f1 a α := by
      simp only [c, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hc, sub_eq_add_neg]
    unfold defect_quantity
    split_ifs with hna
    · refine (hna _ _).trans (max_le (generic_point_eq_2 _ _ _) ?_)
      rw [w.map_neg]
      rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (hna.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun a _ => ht a)
    · refine (w.add_le _ _).trans ?_
      rw [w.map_neg]
      have hs : w (∑ a, (subalg_def_2 * P) (f2 b) a * selection_matrix_submatrix_selection F f1 a α) ≤ Fintype.card κ :=
        (w.sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ht a).trans (by simp))
      linarith [generic_point_eq_2 _ f2 b]
  · rw [hU, Matrix.sub_mul, Matrix.mul_assoc, selection_matrix_mul_submatrix, selection_matrix_mul_submatrix, fromCols_submatrix_commute,
      fromCols_submatrix_commute, hI1, jac_det_field, hI2, mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext b (a | a) <;> simp
  · have frame_derivative_formula := submatrix_det_le_max_det w subalg_def_2 f1
    have hpos := w.pos hM1
    rw [h_p_def_4, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, ← div_eq_mul_inv, one_le_div hpos]
    exact frame_derivative_formula
  · have h_claim : (Matrix.of A).submatrix (Sum.elim f1 f2) id * fromBlocks P (-(P * C * R)) 0 R =
        fromBlocks 1 0 ((subalg_def_2 * P).submatrix f2 id) 1 := by
      rw [← submatrix_mul_assoc, hU, ← hI1, ← jac_det_field, ← hI2]
      ext (i | i) (j | j) <;> rfl
    have det_bound_divisibility := congrArg (fun M => w M.det) h_claim
    simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, map_mul, map_one]
      at det_bound_divisibility
    have frame_derivative_formula : w ((Matrix.of A).submatrix (Sum.elim f1 f2) id).det ≤ height_correction_term_height_correction_bilinear_congruence w A :=
      submatrix_det_le_max_det w (Matrix.of A) _
    rw [← det_bound_divisibility]
    exact mul_le_mul_of_nonneg_right frame_derivative_formula (mul_nonneg (w.nonneg _) (w.nonneg _))

private theorem auxiliary_seq_monotone {F : Type} [Field F] (w : AbsoluteValue F ℝ) {N N' : ℝ} (h : N ≤ N') :
    defect_quantity w N ≤ defect_quantity w N' := by
  unfold defect_quantity
  split_ifs
  · exact le_rfl
  · exact h

private theorem lift_implies_successor_bound {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : b + 1 ≤ G' b := by
  have hG : ∀ x, x + 2 ≤ G x := fun x => (Nat.le_self_pow (by omega) (x + 2)).trans (hL.1.2 x)
  have is_match_at : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hG (G^[n] b)
      omega
  have h_iterate_bound_42 : G^[99] b = G (G^[98] b) := Function.iterate_succ_apply' G 98 b
  have := hG (G^[98] b)
  have := is_match_at 98
  have := hL.2 b
  omega

theorem lift_implies_matrix_decomposition : lift_implies_matrix_decomposition_property := by
  intro G G' hL ι κ μ _ _ _ _ _ F _ w A hvol
  obtain ⟨P, Q, R, c, h1, h2, h3, h4, h5⟩ := matrix_factorization_with_determinant_bound ι κ μ F w A hvol
  refine ⟨P, Q, R, c, h1, fun b α => (h2 b α).trans (auxiliary_seq_monotone w ?_), h3, h4, h5⟩
  have := lift_implies_successor_bound hL (Fintype.card ι + Fintype.card κ + Fintype.card μ)
  have hk : Fintype.card κ + 1 ≤ G' (Fintype.card ι + Fintype.card κ + Fintype.card μ) := by omega
  exact_mod_cast hk

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
