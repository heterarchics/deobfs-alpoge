import Mathlib
import Proofs.lifted_set_symplectic
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.compatible_embedding_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
variable {G g r : ℕ}

def fintype_index (i j : Fin G) : finset_inr_univ G := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem sym_eval_eq (v : upper_triangle_function G) (i j : Fin G) : sym v i j = v (fintype_index i j) := by
  unfold sym fintype_index; rw [of_apply]; split_ifs <;> rfl
theorem sym_preserves_symmetry (v : upper_triangle_function G) : (sym v).IsSymm := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.2 h]
  · rfl
  · simp [sym, h.le, not_le.2 h]
theorem sym_is_symm_inv {τ : triplet_structure G} (h : τ.IsSymm) : sym (restrict_upper τ) = τ := by
  ext i j
  unfold sym; rw [of_apply]; split_ifs
  · rfl
  · exact h.apply i j
theorem sym_additive (v w : upper_triangle_function G) (c : ℂ) : sym (v + c • w) = sym v + c • sym w := by
  ext i j; simp [sym_eval_eq]

section bound_with_fin_indices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def matrix_analytic_at (f : E → Matrix m n ℝ) (x : E) (f' : E → Matrix m n ℝ) : Prop := matrix_analytic_on ℝ f {x} ∧ ∀ z, matrix_fderiv ℝ f x z = f' z
theorem matrix_analytic_at.mk' {f f' : E → Matrix m n ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j) : matrix_analytic_at f x f' :=
  ⟨fun i j _ hy => hy ▸ (h i j).1, fun z => by ext i j; exact (h i j).2 z⟩
theorem matrix_analytic_at.submodule_of_sub {f f' : E → Matrix m n ℝ} (h : matrix_analytic_at f x f') (i j) : AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j := ⟨h.1 i j x rfl, fun z => congrFun₂ (h.2 z) i j⟩
theorem matrix_analytic_at.add {f f' k k' : E → Matrix m n ℝ} (h : matrix_analytic_at f x f') (h' : matrix_analytic_at k x k') :
    matrix_analytic_at (fun y => f y + k y) x fun z => f' z + k' z := matrix_analytic_at.mk' fun i j =>
  ⟨(h.submodule_of_sub i j).1.add (h'.submodule_of_sub i j).1, fun z => by
    rw [Matrix.add_apply, ← (h.submodule_of_sub i j).2, ← (h'.submodule_of_sub i j).2]
    exact congrArg (· z) (fderiv_fun_add (h.submodule_of_sub i j).1.differentiableAt (h'.submodule_of_sub i j).1.differentiableAt)⟩
theorem matrix_analytic_at.smul {f f' : E → Matrix m n ℝ} (h : matrix_analytic_at f x f') (c : ℝ) : matrix_analytic_at (fun y => c • f y) x fun z => c • f' z :=
  matrix_analytic_at.mk' fun i j => ⟨(analyticAt_const (v := c)).mul (h.submodule_of_sub i j).1, fun z => by
    rw [Matrix.smul_apply, ← (h.submodule_of_sub i j).2]
    exact congrArg (· z) (fderiv_fun_const_smul (h.submodule_of_sub i j).1.differentiableAt c)⟩
theorem matrix_analytic_at.neg_2 {f f' : E → Matrix m n ℝ} (h : matrix_analytic_at f x f') : matrix_analytic_at (fun y => -f y) x fun z => -f' z := by
  simpa using h.smul (-1)
theorem matrix_analytic_at.sub_2 {f f' k k' : E → Matrix m n ℝ} (h : matrix_analytic_at f x f') (h' : matrix_analytic_at k x k') :
    matrix_analytic_at (fun y => f y - k y) x fun z => f' z - k' z := by simpa only [sub_eq_add_neg] using h.add h'.neg_2
theorem matrix_analytic_at.transpose_2 {f f' : E → Matrix m n ℝ} (h : matrix_analytic_at f x f') : matrix_analytic_at (fun y => (f y)ᵀ) x fun z => (f' z)ᵀ :=
  matrix_analytic_at.mk' fun i j => h.submodule_of_sub j i
theorem matrix_analytic_at.row_at_label {f f' : E → Matrix l n ℝ} {k k' : E → Matrix m n ℝ} (h : matrix_analytic_at f x f') (h' : matrix_analytic_at k x k') :
    matrix_analytic_at (fun y => fromRows (f y) (k y)) x fun z => fromRows (f' z) (k' z) := matrix_analytic_at.mk' fun i j => by
  rcases i with i | i
  exacts [h.submodule_of_sub i j, h'.submodule_of_sub i j]
theorem matrix_analytic_at.mul (u1 : beta_representation_prop) [Fintype m] {f f' : E → Matrix l m ℝ} {k k' : E → Matrix m n ℝ} (h : matrix_analytic_at f x f') (h' : matrix_analytic_at k x k') :
    matrix_analytic_at (fun y => f y * k y) x fun z => f' z * k x + f x * k' z :=
  have a := (u1 ℝ E {x}).1 l m n f k h.1 h'.1
  ⟨a.1, fun z => by rw [a.2 x rfl, h.2, h'.2]⟩
theorem matrix_analytic_at.action_preserves_membership (u1 : beta_representation_prop) (double_submodule_via_product : derivation_integrality) [Fintype n] [DecidableEq n] {f f' : E → Matrix n n ℝ} (h : matrix_analytic_at f x f')
    (h0 : (f x).det ≠ 0) : matrix_analytic_at (fun y => (f y)⁻¹) x fun z => -((f x)⁻¹ * f' z * (f x)⁻¹) :=
  ⟨((u1 ℝ E {x}).2.2 n f h.1).2.2 fun _ hy => hy ▸ h0, fun z => by rw [(double_submodule_via_product ℝ E n f x z h.1 h0).1, h.2]⟩
end bound_with_fin_indices

theorem sym_submatrix_map_analytic {m n : Type} (a : m → Fin G) (b : n → Fin G) (φ : ℂ →L[ℝ] ℝ) (x : upper_triangle_function G) :
    matrix_analytic_at (fun y : upper_triangle_function G => ((sym y).submatrix a b).map φ) x fun y => ((sym y).submatrix a b).map φ := matrix_analytic_at.mk' fun i j => by
  have e : (fun y : upper_triangle_function G => ((sym y).submatrix a b).map φ i j) =
      φ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : finset_inr_univ G => ℂ) (fintype_index (a i) (b j))) :=
    funext fun y => congrArg φ (sym_eval_eq y _ _)
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ x, fun z => ?_⟩
  rw [e, ContinuousLinearMap.fderiv]; exact (congrFun e z).symm
theorem sym_I_smul_real_imag {m n : Type} (a : m → Fin G) (b : n → Fin G) (z : upper_triangle_function G) :
    ((sym (I • z)).submatrix a b).map re = -((sym z).submatrix a b).map im ∧
      ((sym (I • z)).submatrix a b).map im = ((sym z).submatrix a b).map re := by
  constructor <;> ext i j <;> simp [sym_eval_eq]
theorem sym_block_decomposition_real_imag (T : triplet_structure (g + r)) :
    (at_5 T).map re = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map re + (2 : ℝ)⁻¹ •
      ((-(((delta_i T).map im)⁻¹ * (twist_unit T).map im))ᵀ * (twist_unit T).map re +
        ((twist_unit T).map re)ᵀ * (-(((delta_i T).map im)⁻¹ * (twist_unit T).map im))) ∧
    (at_5 T).map im = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map im + (2 : ℝ)⁻¹ •
      ((-(((delta_i T).map im)⁻¹ * (twist_unit T).map im))ᵀ * (twist_unit T).map im +
        ((twist_unit T).map im)ᵀ * (-(((delta_i T).map im)⁻¹ * (twist_unit T).map im))) := by
  unfold at_5 abs_ev
  rw [toRows₂_fromRows, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp]
  generalize -(((delta_i T).map im)⁻¹ * (twist_unit T).map im) = u
  constructor <;> ext i j <;>
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, real_cast_bound_at_level, smul_eq_mul, add_re, add_im, re_ofReal_mul,
      im_ofReal_mul, re_sum, im_sum, re_mul_ofReal, im_mul_ofReal]

theorem integrality_transfer_through_injective_map {X Y y_matrix X' Y' : Matrix (Fin g) (Fin g) ℝ} {A B A' B' : Matrix (Fin g) (Fin r) ℝ} (P' : neighborhood_structure r ℝ)
    (h : ∀ M : Matrix (Fin g) (Fin r) ℝ, Y * (y_matrix * M) = M) (hX : Xᵀ = X) (hX' : X'ᵀ = X') (hY : y_matrixᵀ = y_matrix) :
    fromRows (-B' - (-Y' * (y_matrix * B) + X * (-(y_matrix * X' * y_matrix) * B + y_matrix * A'))) (-(-(y_matrix * X' * y_matrix) * B + y_matrix * A')) =
      -(fromBlocks (X * y_matrix) (-(Y + X * y_matrix * X)) y_matrix (-(y_matrix * X)) *
        fromRows (A' - (X' * (y_matrix * B) + X * (-(y_matrix * Y' * y_matrix) * B + y_matrix * B'))) (-(-(y_matrix * Y' * y_matrix) * B + y_matrix * B'))) ∧
    P' + (2 : ℝ)⁻¹ • ((-(-(y_matrix * X' * y_matrix) * B + y_matrix * A'))ᵀ * B + (-(y_matrix * B))ᵀ * A' +
        (A'ᵀ * -(y_matrix * B) + Bᵀ * -(-(y_matrix * X' * y_matrix) * B + y_matrix * A'))) =
      P' + (2 : ℝ)⁻¹ • ((-(-(y_matrix * Y' * y_matrix) * B + y_matrix * B'))ᵀ * A + (-(y_matrix * B))ᵀ * A' +
        (A'ᵀ * -(y_matrix * B) + Aᵀ * -(-(y_matrix * Y' * y_matrix) * B + y_matrix * B'))) - (2 : ℝ)⁻¹ • make_tuple (fromRows (A - X * (y_matrix * B)) (-(y_matrix * B)))
        (fromRows (A' - (X' * (y_matrix * B) + X * (-(y_matrix * Y' * y_matrix) * B + y_matrix * B'))) (-(-(y_matrix * Y' * y_matrix) * B + y_matrix * B'))) := by
  constructor
  · rw [fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff]
    constructor <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h] <;> abel
  · generalize -(y_matrix * Y' * y_matrix) * B + y_matrix * B' = d
    rw [add_sub_assoc, ← smul_sub]
    refine congrArg (fun M => P' + (2 : ℝ)⁻¹ • M) ?_
    simp only [make_tuple, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_add, transpose_sub, transpose_mul, hX, hX', hY, neg_neg,
      neg_zero, Matrix.mul_zero]
    abel

theorem weighted_sum_matrix_is_symmetric (y : upper_triangle_function (g + r)) : (delta_i (sym y)).IsSymm := (sym_preserves_symmetry y).submatrix _
theorem sym_composed_analytic (x : upper_triangle_function (g + r)) : AnalyticAt ℂ (fun y => restrict_upper (delta_i (sym y))) x := AnalyticAt.pi fun p => by
  simp only [restrict_upper, delta_i, submatrix_apply, sym_eval_eq]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : finset_inr_univ (g + r) => ℂ) _).analyticAt x

theorem period_map_main_implication_result : period_map_main_implication := by
  intro u1 double_submodule_via_product g r x hx
  have hd : ((delta_i (sym x)).map im).det ≠ 0 := hx.2.2.det_pos.ne'
  have hX := sym_submatrix_map_analytic (Fin.castAdd r) (Fin.castAdd r) reCLM x
  have hY := sym_submatrix_map_analytic (Fin.castAdd r) (Fin.castAdd r) imCLM x
  have hA := sym_submatrix_map_analytic (Fin.castAdd r) (Fin.natAdd g) reCLM x
  have hB := sym_submatrix_map_analytic (Fin.castAdd r) (Fin.natAdd g) imCLM x
  have hP := sym_submatrix_map_analytic (Fin.natAdd g) (Fin.natAdd g) reCLM x
  have hQ := sym_submatrix_map_analytic (Fin.natAdd g) (Fin.natAdd g) imCLM x
  rw [show (⇑reCLM : ℂ → ℝ) = re from rfl] at hX hA hP
  rw [show (⇑imCLM : ℂ → ℝ) = im from rfl] at hY hB hQ
  have hu := (hY.action_preserves_membership u1 double_submodule_via_product hd).mul u1 hB
  have boolean_component_weight : matrix_analytic_at (fun y => abs_ev (sym y)) x _ := (hA.sub_2 (hX.mul u1 hu)).row_at_label hu.neg_2
  have h1 := hP.add (((hu.neg_2.transpose_2.mul u1 hA).add (hA.transpose_2.mul u1 hu.neg_2)).smul 2⁻¹)
  have h2 := hQ.add (((hu.neg_2.transpose_2.mul u1 hB).add (hB.transpose_2.mul u1 hu.neg_2)).smul 2⁻¹)
  rw [funext fun y => (sym_block_decomposition_real_imag (sym y)).1, funext fun y => (sym_block_decomposition_real_imag (sym y)).2]
  refine ⟨sym_composed_analytic x, boolean_component_weight.1, h1.1, h2.1, fun z => ?_⟩
  rw [boolean_component_weight.2, boolean_component_weight.2]
  erw [h1.2, h2.2]
  simp only [(sym_I_smul_real_imag _ _ z).1, (sym_I_smul_real_imag _ _ z).2]
  refine integrality_transfer_through_injective_map _ (fun M => mul_nonsing_inv_cancel_left _ _ hd.isUnit) ((weighted_sum_matrix_is_symmetric x).map re) ((weighted_sum_matrix_is_symmetric z).map re) ?_
  rw [transpose_nonsing_inv]
  exact congrArg _ ((weighted_sum_matrix_is_symmetric x).map im)

theorem iterate_subset_prev {Y : Matrix (Fin (g + r)) (Fin (g + r)) ℝ} (hY : Y.PosDef) (N : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) :
    ((N.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ * (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ *
      N.submatrix (Fin.castAdd r) (Fin.natAdd g)).trace ≤ (Nᵀ * Y⁻¹ * N).trace := by
  have h0 : (Y.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef := hY.submatrix (Fin.castAdd_injective g r)
  obtain ⟨E, e1⟩ : ∃ E : Matrix (Fin g) (Fin (g + r)) ℝ, ∀ {n : Type} (M : Matrix (Fin (g + r)) n ℝ),
      E * M = M.submatrix (Fin.castAdd r) id :=
    ⟨(1 : Matrix _ _ ℝ).submatrix (Fin.castAdd r) id, fun M => by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have hs : Yᵀ = Y := hY.1
  have e2 : E * (Y * Eᵀ) = Y.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
    conv_lhs => rw [← hs, ← transpose_mul, e1, e1]
    ext i j; exact congrFun₂ hs _ _
  have h1 := h0.inv
  have h2 : ∀ M : Matrix (Fin g) (Fin (g + r)) ℝ, E * (Y * (Eᵀ * ((Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ * M))) = M :=
    fun M => by rw [← Matrix.mul_assoc Y, ← Matrix.mul_assoc E, e2, mul_nonsing_inv_cancel_left _ _ h0.det_pos.ne'.isUnit]
  generalize (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ = K at h1 h2
  have hK : Kᵀ = K := h1.1
  have hi : Y⁻¹ᵀ = Y⁻¹ := hY.inv.1
  have a1 := (hY.posSemidef.conjTranspose_mul_mul_same ((Y⁻¹ - Eᵀ * K * E) * N)).trace_nonneg
  have a2 := h1.posSemidef.conjTranspose_mul_mul_same (E * N)
  rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
  rw [show ((Y⁻¹ - Eᵀ * K * E) * N)ᵀ * Y * ((Y⁻¹ - Eᵀ * K * E) * N) = Nᵀ * Y⁻¹ * N - (E * N)ᵀ * K * (E * N) by
    simp only [transpose_mul, transpose_sub, transpose_transpose, hK, hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2,
      mul_nonsing_inv_cancel_left _ _ hY.det_pos.ne'.isUnit, nonsing_inv_mul_cancel_left _ _ hY.det_pos.ne'.isUnit]
    abel, trace_sub, sub_nonneg] at a1
  refine le_trans ?_ a1
  rw [trace, trace, Fin.sum_univ_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => a2.diag_nonneg) (le_of_eq ?_)
  rw [e1]; rfl

theorem divisibility_implies_separation_and_covering_matrix_analyticity_and_symmetric_bounds : trace_inequality_bound_good_uniformization_hypotheses := by
  intro g r T hT
  have h0 : ((delta_i T).map im).PosDef := hT.2.submatrix (Fin.castAdd_injective g r)
  have a1 := iterate_subset_prev hT.2 (T.map re)
  have a2 := iterate_subset_prev hT.2 (T.map im)
  rw [show (T.map re)ᵀ = T.map re from hT.1.map re] at a1
  rw [show (T.map im)ᵀ = T.map im from hT.1.map im, mul_nonsing_inv _ hT.2.det_pos.ne'.isUnit, Matrix.one_mul] at a2
  rw [cast_to_complex, toBlocks_fromBlocks₁₂, trace_neg, neg_neg, trace_add]
  refine le_trans (le_of_eq ?_) (add_le_add a2 a1)
  rw [← trace_add]
  have hX : ((delta_i T).map re)ᵀ = (delta_i T).map re := (hT.1.submatrix _).map re
  have hK : ((delta_i T).map im)⁻¹ᵀ = ((delta_i T).map im)⁻¹ := h0.inv.1
  have h := fun M : Matrix (Fin g) (Fin r) ℝ => mul_nonsing_inv_cancel_left _ M h0.det_pos.ne'.isUnit
  refine congrArg trace (show _ = ((twist_unit T).map im)ᵀ * ((delta_i T).map im)⁻¹ * (twist_unit T).map im +
    ((twist_unit T).map re)ᵀ * ((delta_i T).map im)⁻¹ * (twist_unit T).map re from ?_)
  simp only [neg_j_times_tau, cast_to_complex, abs_ev, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_sub, transpose_mul, hX, hK, h, neg_neg]
  abel

end theta_series_lie_algebra.good_uniformization_hypotheses.compatible_embedding_structure
