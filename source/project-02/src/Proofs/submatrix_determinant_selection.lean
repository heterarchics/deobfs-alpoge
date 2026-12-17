module
public import Proofs.derivation_approximation_main
public import Proofs.determinant_inequality_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.submatrix_selection
open Matrix Module

theorem submatrix_det_le_max_det {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι) : w (X.submatrix f id).det ≤ height_correction_term_height_correction_bilinear_congruence w X :=
  le_ciSup (f := fun f : κ → ι => w (Matrix.of fun b a => X (f b) a).det) (Set.finite_range _).bddAbove f

theorem exists_nonsingular_submatrix_submatrix_selection {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (h : 0 < height_correction_term_height_correction_bilinear_congruence w X) :
    ∃ f : κ → ι, (X.submatrix f id).det ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : height_correction_term_height_correction_bilinear_congruence w X = 0 := by
    have hf : ∀ f : κ → ι, w (Matrix.of fun b a => X (f b) a).det = 0 := fun f => by
      rw [show (Matrix.of fun b a => X (f b) a) = X.submatrix f id from rfl, hc f, map_zero]
    simp only [height_correction_term_height_correction_bilinear_congruence, hf, Real.iSup_const_zero]
  linarith

theorem injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, h_deformation, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (h_deformation.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_ring_extension : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h_ring_extension)).ne_zero

theorem cramer_rule_entry {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F)
    (M : Matrix κ κ F) (α : ι) (a : κ) : (X * M⁻¹) α a = (M.updateRow a (X α)).det / M.det := by
  have h1 : (X * M.adjugate) α a = (M.updateRow a (X α)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1,
    div_eq_inv_mul]

theorem max_submatrix_entry_bound {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι)
    (hmax : ∀ g : κ → ι, w (X.submatrix g id).det ≤ w (X.submatrix f id).det)
    (kernel_nonzero : (X.submatrix f id).det ≠ 0) (α : ι) (a : κ) : w ((X * (X.submatrix f id)⁻¹) α a) ≤ 1 := by
  have bound_monotone_exponent : (X.submatrix f id).updateRow a (X α) = X.submatrix (Function.update f a α) id := by
    ext i j
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [cramer_rule_entry, map_div₀, bound_monotone_exponent, div_le_one (w.pos kernel_nonzero)]
  exact hmax _

theorem submatrix_mul_assoc {F ι κ μ ν : Type} [Field F] [Fintype κ] (X : Matrix ι κ F) (Y : Matrix κ μ F)
    (f : ν → ι) : (X * Y).submatrix f id = X.submatrix f id * Y := by
  ext i j
  rfl

theorem fromCols_submatrix_commute {F ι κ μ ν : Type} (X : Matrix ι κ F) (Y : Matrix ι μ F) (f : ν → ι) :
    (fromCols X Y).submatrix f id = fromCols (X.submatrix f id) (Y.submatrix f id) := by
  ext i (j | j) <;> rfl

def selection_matrix_submatrix_selection (F : Type) {ι ν : Type} [Field F] [DecidableEq ι] (f : ν → ι) : Matrix ν ι F :=
  Matrix.of fun i α => if α = f i then 1 else 0

theorem selection_matrix_mul_submatrix {F ι κ ν : Type} [Field F] [Fintype ι] [DecidableEq ι] (f : ν → ι)
    (Y : Matrix ι κ F) : selection_matrix_submatrix_selection F f * Y = Y.submatrix f id := by
  ext i j
  simp [selection_matrix_submatrix_selection, Matrix.mul_apply, ite_mul]

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.submatrix_selection

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Matrix Module bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.submatrix_selection

theorem block_decomposition_instance : block_decomposition_property := by
  intro ι κ μ _ _ _ _ _
  refine ⟨Fintype.card κ + 1, ?_⟩
  intro F _ w A hvol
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

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
