module
public import Proofs.lseries_height_regulator

@[expose] public section

namespace valuation_height_bounds_4

open Matrix Finset

private noncomputable def quadratic_form_matrix {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

private def int_vec_to_real_valuation_height_bounds_5 {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i => (v i : ℝ)

private def lower_bound_for_integer_vectors {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) : Prop :=
  ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v)

private lemma quadratic_form_double_sum_equals_evaluation {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℤ) :
    ∑ i, ∑ j, B i j * (v i : ℝ) * (v j : ℝ) = quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v) := by
  simp only [quadratic_form_matrix, dotProduct, mulVec, int_vec_to_real_valuation_height_bounds_5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma quadratic_form_congruence_change_valuation_height_bounds_5 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) :
    quadratic_form_matrix (U.map (Int.castRingHom ℝ) * B * (U.map (Int.castRingHom ℝ))ᵀ) (int_vec_to_real_valuation_height_bounds_5 w) =
      quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 (Uᵀ *ᵥ w)) := by
  have hw : int_vec_to_real_valuation_height_bounds_5 (Uᵀ *ᵥ w) = (U.map (Int.castRingHom ℝ))ᵀ *ᵥ int_vec_to_real_valuation_height_bounds_5 w := by
    funext i
    rw [show int_vec_to_real_valuation_height_bounds_5 w = ⇑(Int.castRingHom ℝ) ∘ w from rfl]
    simpa [int_vec_to_real_valuation_height_bounds_5, transpose_map] using RingHom.map_mulVec (Int.castRingHom ℝ) Uᵀ w i
  rw [hw, quadratic_form_matrix, quadratic_form_matrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

private lemma matrix_col_mul_eq_transpose_matvec {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℤ) (l : Fin k) :
    (V * U) l = Uᵀ *ᵥ V l := by
  funext m
  simp only [mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma gl_transpose_preserves_nonzero {k : ℕ} (U : GL (Fin k) ℤ) {w : Fin k → ℤ} (hw : w ≠ 0) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w ≠ 0 := by
  intro h
  apply hw
  have h1 : ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one, one_mulVec]
  rw [← h1, h, mulVec_zero]

private lemma gl_transpose_inverse_cancellation {k : ℕ} (U : GL (Fin k) ℤ) (v : Fin k → ℤ) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      (((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    transpose_one, one_mulVec]

private lemma gl_det_squared_is_one {k : ℕ} (U : GL (Fin k) ℤ) :
    ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) = 1 := by
  have h : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (isUnit_iff_isUnit_det _).mp U.isUnit
  rcases Int.isUnit_iff.mp h with h | h <;> simp [h]

private noncomputable def congruence_transform_valuation_height_bounds_5 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ) * B *
    ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ))ᵀ

private lemma congruence_quadratic_form_identity {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℤ) :
    quadratic_form_matrix (congruence_transform_valuation_height_bounds_5 U B) (int_vec_to_real_valuation_height_bounds_5 w) =
      quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w)) :=
  quadratic_form_congruence_change_valuation_height_bounds_5 B U w

private lemma congruence_preserves_symm_det_bound {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (U : GL (Fin k) ℤ)
    (hB : B.IsSymm) (hμ : lower_bound_for_integer_vectors B μ) :
    (congruence_transform_valuation_height_bounds_5 U B).IsSymm ∧ (congruence_transform_valuation_height_bounds_5 U B).det = B.det ∧ lower_bound_for_integer_vectors (congruence_transform_valuation_height_bounds_5 U B) μ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [congruence_transform_valuation_height_bounds_5, IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  · have hd : ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ)).det =
        ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) := (RingHom.map_det _ _).symm
    simp only [congruence_transform_valuation_height_bounds_5, det_mul, det_transpose, hd]
    linear_combination B.det * gl_det_squared_is_one U
  · intro w hw
    rw [congruence_quadratic_form_identity]
    exact hμ _ (gl_transpose_preserves_nonzero U hw)

private def first_row_tail {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => B 0 j.succ

private noncomputable def schur_complement_valuation_height_bounds_5 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i.succ j.succ - B 0 i.succ * B 0 j.succ / B 0 0

private lemma cons_cast_commutes {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    int_vec_to_real_valuation_height_bounds_5 (Fin.cons x y : Fin (n + 1) → ℤ) = Fin.cons (x : ℝ) (int_vec_to_real_valuation_height_bounds_5 y) := by
  funext i
  cases i using Fin.cases <;> rfl

private lemma quadratic_form_schur_decomposition_valuation_height_bounds_5 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsSymm)
    (h0 : B 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    quadratic_form_matrix B (Fin.cons x y) =
      B 0 0 * (x + first_row_tail B ⬝ᵥ y / B 0 0) ^ 2 + quadratic_form_matrix (schur_complement_valuation_height_bounds_5 B) y := by
  have hsym : ∀ i : Fin n, B i.succ 0 = B 0 i.succ := fun i => hB.apply 0 i.succ
  have key : quadratic_form_matrix (schur_complement_valuation_height_bounds_5 B) y =
      ∑ i, y i * ∑ j, B i.succ j.succ * y j - (first_row_tail B ⬝ᵥ y) ^ 2 / B 0 0 := by
    have hsq : (first_row_tail B ⬝ᵥ y) ^ 2 / B 0 0 =
        ∑ i, y i * ∑ j, B 0 i.succ * B 0 j.succ / B 0 0 * y j := by
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [first_row_tail]; ring
    rw [hsq, ← Finset.sum_sub_distrib, quadratic_form_matrix, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    simp only [mulVec, dotProduct, schur_complement_valuation_height_bounds_5, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : quadratic_form_matrix B (Fin.cons x y) = B 0 0 * x ^ 2 + 2 * x * (first_row_tail B ⬝ᵥ y) +
      ∑ i, y i * ∑ j, B i.succ j.succ * y j := by
    simp only [quadratic_form_matrix, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hsym, mul_add, Finset.sum_add_distrib, first_row_tail]
    have h3 : ∑ i, y i * (B 0 i.succ * x) = x * ∑ i, B 0 i.succ * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    ring
  rw [e1, key]
  field_simp
  ring

private lemma det_schur_complement_product {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) (h0 : B 0 0 ≠ 0) : B.det = B 0 0 * (schur_complement_valuation_height_bounds_5 B).det := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => -(B i.succ 0 / B 0 0)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => B i j + c i * B 0 j
  have hA : A.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  rw [← hA, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by
    simp only [A, c, of_apply, Fin.cons_succ]
    field_simp
    ring
  have hs : A.submatrix Fin.succ Fin.succ = schur_complement_valuation_height_bounds_5 B := by
    ext i j
    simp only [A, c, schur_complement_valuation_height_bounds_5, submatrix_apply, of_apply, Fin.cons_succ, hB.apply 0 i.succ]
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs,
    Fin.val_zero, pow_zero, one_mul, A, c, of_apply, Fin.cons_zero]

private lemma transform_preserves_symmetry {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) : (schur_complement_valuation_height_bounds_5 B).IsSymm := by
  ext i j
  simp only [schur_complement_valuation_height_bounds_5, transpose_apply, of_apply, hB.apply i.succ j.succ]
  ring

private lemma round_minus_t_plus_t_sq_le_quarter (t : ℝ) : ((round (-t) : ℝ) + t) ^ 2 ≤ 1 / 4 := by
  have h2 := abs_sub_round (-t)
  rw [← abs_neg] at h2
  have h4 : |(round (-t) : ℝ) + t| ≤ 1 / 2 := by
    convert h2 using 2
    ring
  rw [← sq_abs]
  nlinarith [abs_nonneg ((round (-t) : ℝ) + t)]

private lemma transform_reduces_threshold {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (h0 : 0 < B 0 0) (hμ : lower_bound_for_integer_vectors B μ) :
    lower_bound_for_integer_vectors (schur_complement_valuation_height_bounds_5 B) (μ - B 0 0 / 4) := by
  intro y hy
  have boolean_component_weight : (Fin.cons (round (-(first_row_tail B ⬝ᵥ int_vec_to_real_valuation_height_bounds_5 y / B 0 0))) y : Fin (n + 1) → ℤ) ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa using congrFun h i.succ
  have h1 := hμ _ boolean_component_weight
  rw [cons_cast_commutes, quadratic_form_schur_decomposition_valuation_height_bounds_5 hB h0.ne'] at h1
  have h2 := round_minus_t_plus_t_sq_le_quarter (first_row_tail B ⬝ᵥ int_vec_to_real_valuation_height_bounds_5 y / B 0 0)
  nlinarith

private lemma quadratic_form_of_standard_basis_vector {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 (Fin.cons 1 0 : Fin (n + 1) → ℤ)) = B 0 0 := by
  simp [quadratic_form_matrix, dotProduct, mulVec, Fin.sum_univ_succ, int_vec_to_real_valuation_height_bounds_5]

private lemma nonzero_integer_vector_is_g_times_gl_column {n : ℕ} (v : Fin (n + 1) → ℤ) (boolean_component_weight : v ≠ 0) :
    ∃ (U : GL (Fin (n + 1)) ℤ) (g : ℤ), v = g • (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 := by
  classical
  obtain ⟨r, bM, bN, f, a, snf⟩ :=
    (Submodule.span ℤ {v}).smithNormalForm (Pi.basisFun ℤ (Fin (n + 1)))
  have hr : r ≤ 1 := by
    have h1 := Module.finrank_eq_card_basis bN
    have h2 := finrank_span_le_card (R := ℤ) ({v} : Set (Fin (n + 1) → ℤ))
    simp only [Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2
    omega
  have h_weight_cond_2 : v ∈ Submodule.span ℤ {v} := Submodule.subset_span rfl
  have hsum := congrArg Subtype.val (bN.sum_repr ⟨v, h_weight_cond_2⟩)
  obtain _ | _ | r := r
  · simp at hsum
    exact absurd hsum.symm boolean_component_weight
  · rw [Fin.sum_univ_one, Submodule.coe_smul, snf, smul_smul] at hsum
    let bM' := bM.reindex (Equiv.swap 0 (f 0))
    let T := (Pi.basisFun ℤ (Fin (n + 1))).toMatrix bM'
    have hT : IsUnit T := by
      let _ := (Pi.basisFun ℤ (Fin (n + 1))).invertibleToMatrix bM'
      exact isUnit_of_invertible T
    have h_tendsto : IsUnit Tᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hT
    refine ⟨h_tendsto.unit, bN.repr ⟨v, h_weight_cond_2⟩ 0 * a 0, hsum.symm.trans ?_⟩
    congr 1
    funext j
    simp [IsUnit.unit_spec, T, bM', Module.Basis.toMatrix_apply]
  · omega

private lemma transpose_mul_std_basis_eq_first_col {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Uᵀ *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℤ) = U 0 := by
  funext j
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

private lemma std_basis_vector_nonzero {n : ℕ} : (Fin.cons 1 0 : Fin (n + 1) → ℤ) ≠ 0 := fun h => by
  simpa using congrFun h 0

private lemma quadratic_form_scales_by_g_squared {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (g : ℤ) (w : Fin k → ℤ) :
    quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 (g • w)) = (g : ℝ) ^ 2 * quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 w) := by
  have : int_vec_to_real_valuation_height_bounds_5 (g • w) = (g : ℝ) • int_vec_to_real_valuation_height_bounds_5 w := by
    funext i
    simp [int_vec_to_real_valuation_height_bounds_5]
  rw [this, quadratic_form_matrix, mulVec_smul, smul_dotProduct, dotProduct_smul, quadratic_form_matrix]
  simp only [smul_eq_mul]
  ring

private lemma reduce_diagonal_entry_via_GL {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : lower_bound_for_integer_vectors B μ) (v : Fin (n + 1) → ℤ) (boolean_component_weight : v ≠ 0) :
    ∃ U : GL (Fin (n + 1)) ℤ, (congruence_transform_valuation_height_bounds_5 U B).IsSymm ∧ (congruence_transform_valuation_height_bounds_5 U B).det = B.det ∧
      lower_bound_for_integer_vectors (congruence_transform_valuation_height_bounds_5 U B) μ ∧ congruence_transform_valuation_height_bounds_5 U B 0 0 ≤ quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v) := by
  obtain ⟨U, g, hg⟩ := nonzero_integer_vector_is_g_times_gl_column v boolean_component_weight
  obtain ⟨h1, h2, h3⟩ := congruence_preserves_symm_det_bound U hB hμ
  refine ⟨U, h1, h2, h3, ?_⟩
  have h_bound_26 : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 ≠ 0 := by
    intro h
    apply boolean_component_weight
    rw [hg, h, smul_zero]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply boolean_component_weight
    rw [hg, zero_smul]
  have first_map_eq : congruence_transform_valuation_height_bounds_5 U B 0 0 =
      quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0)) := by
    rw [← quadratic_form_of_standard_basis_vector (congruence_transform_valuation_height_bounds_5 U B), congruence_quadratic_form_identity, transpose_mul_std_basis_eq_first_col]
  have hpos := hμ _ h_bound_26
  have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
    nlinarith [sq_abs (g : ℝ)]
  rw [first_map_eq, hg, quadratic_form_scales_by_g_squared]
  nlinarith

private lemma sublevel_set_of_quadratic_form_is_finite : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → lower_bound_for_integer_vectors B μ → ∀ c : ℝ, {v : Fin k → ℤ | quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v) ≤ c}.Finite
  | 0, _, _, _, _, _, _ => Set.toFinite _
  | n + 1, B, μ, hB, hμ0, hμ, c => by
    let S := {q : ℝ | ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v) = q}
    have nonempty_set : S.Nonempty := ⟨_, Fin.cons 1 0, std_basis_vector_nonzero, rfl⟩
    have h_bdd_above : BddBelow S := ⟨μ, by rintro q ⟨v, boolean_component_weight, rfl⟩; exact hμ v boolean_component_weight⟩
    have hinf : μ ≤ sInf S := le_csInf nonempty_set (by rintro q ⟨v, boolean_component_weight, rfl⟩; exact hμ v boolean_component_weight)
    have exists_orthogonal_nilpotent_element : lower_bound_for_integer_vectors B (sInf S) := fun v boolean_component_weight => csInf_le h_bdd_above ⟨v, boolean_component_weight, rfl⟩
    obtain ⟨q, ⟨v, boolean_component_weight, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt nonempty_set (show sInf S < 4 / 3 * sInf S by linarith)
    obtain ⟨U, h1, h2, h3, h4⟩ := reduce_diagonal_entry_via_GL hB (by linarith) exists_orthogonal_nilpotent_element v boolean_component_weight
    have hm1 : sInf S ≤ congruence_transform_valuation_height_bounds_5 U B 0 0 := by
      have := h3 _ std_basis_vector_nonzero
      rwa [quadratic_form_of_standard_basis_vector] at this
    have hm0 : 0 < congruence_transform_valuation_height_bounds_5 U B 0 0 := by linarith
    have hS := transform_reduces_threshold h1 hm0 h3
    have hY := sublevel_set_of_quadratic_form_is_finite n _ _ (transform_preserves_symmetry h1) (by linarith) hS c
    have hfin : {w : Fin (n + 1) → ℤ | quadratic_form_matrix (congruence_transform_valuation_height_bounds_5 U B) (int_vec_to_real_valuation_height_bounds_5 w) ≤ c}.Finite := by
      refine (hY.biUnion fun y _ => (Set.finite_Icc
        (-⌈|first_row_tail (congruence_transform_valuation_height_bounds_5 U B) ⬝ᵥ int_vec_to_real_valuation_height_bounds_5 y / congruence_transform_valuation_height_bounds_5 U B 0 0| + |c| / congruence_transform_valuation_height_bounds_5 U B 0 0 + 1⌉)
        ⌈|first_row_tail (congruence_transform_valuation_height_bounds_5 U B) ⬝ᵥ int_vec_to_real_valuation_height_bounds_5 y / congruence_transform_valuation_height_bounds_5 U B 0 0| + |c| / congruence_transform_valuation_height_bounds_5 U B 0 0 + 1⌉).image
          fun x : ℤ => (Fin.cons x y : Fin (n + 1) → ℤ)).subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [← Fin.cons_self_tail w, cons_cast_commutes, quadratic_form_schur_decomposition_valuation_height_bounds_5 h1 hm0.ne'] at hw
      generalize ht : first_row_tail (congruence_transform_valuation_height_bounds_5 U B) ⬝ᵥ int_vec_to_real_valuation_height_bounds_5 (Fin.tail w) / congruence_transform_valuation_height_bounds_5 U B 0 0 = t at hw
      have zero_character_bounded_denominator : 0 ≤ quadratic_form_matrix (schur_complement_valuation_height_bounds_5 (congruence_transform_valuation_height_bounds_5 U B)) (int_vec_to_real_valuation_height_bounds_5 (Fin.tail w)) := by
        by_cases h0 : Fin.tail w = 0
        · have : int_vec_to_real_valuation_height_bounds_5 (Fin.tail w) = 0 := by funext i; simp [int_vec_to_real_valuation_height_bounds_5, h0]
          simp [this, quadratic_form_matrix]
        · linarith [hS _ h0]
      have hsq : 0 ≤ congruence_transform_valuation_height_bounds_5 U B 0 0 * ((w 0 : ℝ) + t) ^ 2 := by positivity
      refine Set.mem_biUnion (x := Fin.tail w) (by simp only [Set.mem_ofPred_eq]; linarith)
        ⟨w 0, ?_, Fin.cons_self_tail w⟩
      rw [ht]
      have hc : 0 ≤ |c| / congruence_transform_valuation_height_bounds_5 U B 0 0 := div_nonneg (abs_nonneg c) hm0.le
      have hx : ((w 0 : ℝ) + t) ^ 2 ≤ |c| / congruence_transform_valuation_height_bounds_5 U B 0 0 := by
        rw [le_div_iff₀ hm0]
        nlinarith [le_abs_self c]
      have hx2 : |(w 0 : ℝ) + t| ≤ |c| / congruence_transform_valuation_height_bounds_5 U B 0 0 + 1 := by
        rcases le_or_gt (|(w 0 : ℝ) + t|) 1 with h | h
        · linarith
        · nlinarith [sq_abs ((w 0 : ℝ) + t)]
      have hx3 : |(w 0 : ℝ)| ≤ |t| + |c| / congruence_transform_valuation_height_bounds_5 U B 0 0 + 1 := by
        have := abs_sub ((w 0 : ℝ) + t) t
        rw [add_sub_cancel_right] at this
        linarith
      have h_x_le_shift : ((|w 0| : ℤ) : ℝ) ≤ ((⌈|t| + |c| / congruence_transform_valuation_height_bounds_5 U B 0 0 + 1⌉ : ℤ) : ℝ) := by
        rw [Int.cast_abs]
        exact hx3.trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast h_x_le_shift)
    refine (hfin.image fun w => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ w).subset ?_
    intro v boolean_component_weight
    refine ⟨((U⁻¹ : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ v, ?_,
      gl_transpose_inverse_cancellation U v⟩
    simp only [Set.mem_ofPred_eq, congruence_quadratic_form_identity, gl_transpose_inverse_cancellation]
    exact boolean_component_weight

private lemma depth_achieved_by_height {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : lower_bound_for_integer_vectors B μ) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ lower_bound_for_integer_vectors B (quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v)) := by
  let e : Fin (n + 1) → ℤ := Fin.cons 1 0
  let s := {v : Fin (n + 1) → ℤ | v ≠ 0 ∧ quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v) ≤ quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 e)}
  have hs : s.Finite := (sublevel_set_of_quadratic_form_is_finite _ B μ hB hμ0 hμ (quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 e))).subset
    fun v boolean_component_weight => boolean_component_weight.2
  obtain ⟨v, boolean_component_weight, exists_orthogonal_nilpotent_element⟩ := Set.exists_min_image s (fun v => quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v)) hs
    ⟨e, std_basis_vector_nonzero, le_rfl⟩
  refine ⟨v, boolean_component_weight.1, fun w hw => ?_⟩
  by_cases h : quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 w) ≤ quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 e)
  · exact exists_orthogonal_nilpotent_element w ⟨hw, h⟩
  · linarith [boolean_component_weight.2]

private lemma triangular_number_recurrence_identity (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [Nat.add_sub_cancel]
  rcases n with _ | p
  · rfl
  · rw [show (p + 1 + 1) * (p + 1) = (p + 1) * (p + 1 - 1) + 2 * (p + 1) by
      rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]

private lemma product_bound_by_determinant : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → lower_bound_for_integer_vectors B μ → ∃ U : GL (Fin k) ℤ,
      ∏ l, quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 ((U : Matrix (Fin k) (Fin k) ℤ) l)) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * B.det
  | 0, B, _, _, _, _ => ⟨1, by simp⟩
  | n + 1, B, μ, hB, hμ0, hμ => by
    obtain ⟨v, boolean_component_weight, min_image_witness_2⟩ := depth_achieved_by_height hB hμ0 hμ
    have h_v_pos_2 : 0 < quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 v) := lt_of_lt_of_le hμ0 (hμ v boolean_component_weight)
    obtain ⟨U, h1, h2, h3, h4⟩ := reduce_diagonal_entry_via_GL hB h_v_pos_2 min_image_witness_2 v boolean_component_weight
    have hm : lower_bound_for_integer_vectors (congruence_transform_valuation_height_bounds_5 U B) (congruence_transform_valuation_height_bounds_5 U B 0 0) := fun w hw => le_trans h4 (h3 w hw)
    have hm0 : 0 < congruence_transform_valuation_height_bounds_5 U B 0 0 := by
      have := h3 _ std_basis_vector_nonzero
      rw [quadratic_form_of_standard_basis_vector] at this
      linarith
    have hS := transform_reduces_threshold h1 hm0 hm
    obtain ⟨V, hV⟩ := product_bound_by_determinant n (schur_complement_valuation_height_bounds_5 (congruence_transform_valuation_height_bounds_5 U B)) _ (transform_preserves_symmetry h1)
      (by linarith) hS
    let x : Fin n → ℤ := fun l =>
      round (-(first_row_tail (congruence_transform_valuation_height_bounds_5 U B) ⬝ᵥ int_vec_to_real_valuation_height_bounds_5 ((V : Matrix (Fin n) (Fin n) ℤ) l) /
        congruence_transform_valuation_height_bounds_5 U B 0 0))
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of
      (Fin.cons (Fin.cons 1 0) fun l => Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))
    have deriv_u_eq_one : IsUnit (V : Matrix (Fin n) (Fin n) ℤ).det := (isUnit_iff_isUnit_det _).mp V.isUnit
    have hVl : ∀ l, (V : Matrix (Fin n) (Fin n) ℤ) l ≠ 0 := fun l h => by
      rw [det_eq_zero_of_row_eq_zero l fun j => congrFun h j] at deriv_u_eq_one
      exact not_isUnit_zero deriv_u_eq_one
    have h_det_eq_2 : W.det = (V : Matrix (Fin n) (Fin n) ℤ).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [W, submatrix]
      rfl
    have hW : IsUnit W := by
      rw [isUnit_iff_isUnit_det, h_det_eq_2]
      exact deriv_u_eq_one
    refine ⟨hW.unit * U, ?_⟩
    have height_bound_bilinear : ∀ l, quadratic_form_matrix B (int_vec_to_real_valuation_height_bounds_5 (((hW.unit * U : GL (Fin (n + 1)) ℤ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l)) = quadratic_form_matrix (congruence_transform_valuation_height_bounds_5 U B) (int_vec_to_real_valuation_height_bounds_5 (W l)) := by
      intro l
      rw [Units.val_mul, IsUnit.unit_spec, matrix_col_mul_eq_transpose_matvec, congruence_quadratic_form_identity]
    simp only [height_bound_bilinear]
    rw [Fin.prod_univ_succ]
    have h_w_nonneg : W 0 = Fin.cons 1 0 := rfl
    have hWs : ∀ l, W l.succ = Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l) := fun l => rfl
    simp only [h_w_nonneg, hWs, quadratic_form_of_standard_basis_vector]
    have hfac : ∀ l ∈ Finset.univ, quadratic_form_matrix (congruence_transform_valuation_height_bounds_5 U B)
        (int_vec_to_real_valuation_height_bounds_5 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) ≤
        4 / 3 * quadratic_form_matrix (schur_complement_valuation_height_bounds_5 (congruence_transform_valuation_height_bounds_5 U B))
          (int_vec_to_real_valuation_height_bounds_5 ((V : Matrix (Fin n) (Fin n) ℤ) l)) := by
      intro l _
      have hq := hS _ (hVl l)
      rw [cons_cast_commutes, quadratic_form_schur_decomposition_valuation_height_bounds_5 h1 hm0.ne']
      have hr := round_minus_t_plus_t_sq_le_quarter
        (first_row_tail (congruence_transform_valuation_height_bounds_5 U B) ⬝ᵥ int_vec_to_real_valuation_height_bounds_5 ((V : Matrix (Fin n) (Fin n) ℤ) l) / congruence_transform_valuation_height_bounds_5 U B 0 0)
      nlinarith
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ quadratic_form_matrix (congruence_transform_valuation_height_bounds_5 U B)
        (int_vec_to_real_valuation_height_bounds_5 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) := by
      intro l _
      refine hm0.le.trans (hm _ fun h => hVl l ?_)
      funext j
      simpa using congrFun h j.succ
    have H_product_rule := Finset.prod_le_prod₀ hnn hfac
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at H_product_rule
    rw [triangular_number_recurrence_identity, pow_add, ← h2, det_schur_complement_product h1 hm0.ne']
    calc congruence_transform_valuation_height_bounds_5 U B 0 0 * ∏ l, quadratic_form_matrix (congruence_transform_valuation_height_bounds_5 U B)
          (int_vec_to_real_valuation_height_bounds_5 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l)))
        ≤ congruence_transform_valuation_height_bounds_5 U B 0 0 * ((4 / 3) ^ n * ∏ l, quadratic_form_matrix (schur_complement_valuation_height_bounds_5 (congruence_transform_valuation_height_bounds_5 U B))
          (int_vec_to_real_valuation_height_bounds_5 ((V : Matrix (Fin n) (Fin n) ℤ) l))) :=
          mul_le_mul_of_nonneg_left H_product_rule hm0.le
      _ ≤ congruence_transform_valuation_height_bounds_5 U B 0 0 * ((4 / 3) ^ n * ((4 / 3 : ℝ) ^ (n * (n - 1) / 2) *
          (schur_complement_valuation_height_bounds_5 (congruence_transform_valuation_height_bounds_5 U B)).det)) := by gcongr
      _ = (4 / 3 : ℝ) ^ (n * (n - 1) / 2) * (4 / 3) ^ n *
          (congruence_transform_valuation_height_bounds_5 U B 0 0 * (schur_complement_valuation_height_bounds_5 (congruence_transform_valuation_height_bounds_5 U B)).det) := by ring

theorem reduction_positive_definite_matrix_result : reduction_positive_definite_matrix := by
  intro k B μ hB hμ0 hμ
  have exists_orthogonal_nilpotent_element : lower_bound_for_integer_vectors B μ := fun v boolean_component_weight => by
    rw [← quadratic_form_double_sum_equals_evaluation]
    exact hμ v boolean_component_weight
  obtain ⟨U, hU⟩ := product_bound_by_determinant k B μ hB hμ0 exists_orthogonal_nilpotent_element
  refine ⟨U, ?_⟩
  simpa only [quadratic_form_double_sum_equals_evaluation] using hU

end valuation_height_bounds_4
