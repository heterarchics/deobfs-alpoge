module
public import Proofs.mahler_measure_lattice_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix height_discriminant_degree_bounds

private def schur_complement_gaussian_theta_transformations_2 {g : ℕ} (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun j k ↦ Y j.succ k.succ - Y 0 j.succ * Y 0 k.succ / Y 0 0

private theorem schur_complement_quadratic_form {g : ℕ}
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (x : Fin g → ℝ) :
    x ⬝ᵥ schur_complement_gaussian_theta_transformations_2 Y *ᵥ x = ∑ i, x i * ∑ j, Y i.succ j.succ * x j -
      (∑ j, Y 0 j.succ * x j) ^ 2 / Y 0 0 := by
  simp only [dotProduct, mulVec, schur_complement_gaussian_theta_transformations_2, of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [sq, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem block_decomposition_quadratic_form {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) (t : ℝ) (x : Fin g → ℝ) :
    (Fin.cons t x : Fin (g + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.cons t x : Fin (g + 1) → ℝ) =
      Y 0 0 * (t + (∑ j, Y 0 j.succ * x j) / Y 0 0) ^ 2 + x ⬝ᵥ schur_complement_gaussian_theta_transformations_2 Y *ᵥ x := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  rw [schur_complement_quadratic_form]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs, mul_add,
    Finset.sum_add_distrib]
  have e : ∑ i, x i * (Y 0 i.succ * t) = t * ∑ j, Y 0 j.succ * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  field_simp
  ring

private theorem determinant_schur_complement {g : ℕ}
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) :
    Y.det = Y 0 0 * (schur_complement_gaussian_theta_transformations_2 Y).det := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ :=
    1 - Matrix.of fun i j ↦ if j = 0 ∧ i ≠ 0 then Y i 0 / Y 0 0 else 0 with hL
  have h_exp_growth : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hji : i < j := hij
    have hj : j ≠ 0 := fun h ↦ by simp [h] at hji
    simp [hL, hj, one_apply, hji.ne]
  have h_theta_5 : L.det = 1 := by
    rw [det_of_isLowerTriangular L h_exp_growth]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hL]
  have subfield_gen_canonical_le : ∀ i k, (L * Y) i k = Y i k - if i ≠ 0 then Y i 0 / Y 0 0 * Y 0 k else 0 := by
    intro i k
    rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, mul_apply]
    congr 1
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  have h1 : (L * Y).det = Y.det := by rw [det_mul, h_theta_5, one_mul]
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin g, (L * Y) i.succ 0 = 0 := fun i ↦ by
    rw [subfield_gen_canonical_le]; simp [hs]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  congr 1
  · simp [subfield_gen_canonical_le]
  · congr 1
    ext j k
    simp [subfield_gen_canonical_le, schur_complement_gaussian_theta_transformations_2, hs]
    ring

private theorem schur_complement_posdef {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : (schur_complement_gaussian_theta_transformations_2 Y).PosDef := by
  have hT : Yᵀ = Y := by
    have := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hT 0) j.succ
  have h0 : 0 < Y 0 0 := hY.diag_pos
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [transpose_apply, schur_complement_gaussian_theta_transformations_2, of_apply]
    rw [show Y k.succ j.succ = Y j.succ k.succ by
      simpa [transpose_apply] using congrFun (congrFun hT j.succ) k.succ]
    ring
  · have boolean_component_weight : (Fin.cons (-(∑ j, Y 0 j.succ * x j) / Y 0 0) x : Fin (g + 1) → ℝ) ≠ 0 := by
      intro h
      apply hx
      funext j
      simpa using congrFun h j.succ
    have hp := hY.dotProduct_mulVec_pos boolean_component_weight
    rw [star_trivial, block_decomposition_quadratic_form hT h0.ne'] at hp
    rw [star_trivial]
    have : -(∑ j, Y 0 j.succ * x j) / Y 0 0 + (∑ j, Y 0 j.succ * x j) / Y 0 0 = 0 := by ring
    simpa [this] using hp

private def border_matrix_construction {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 r) fun i ↦ Fin.cons 0 (W i))

private theorem modified_matrix_det_eq {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (border_matrix_construction r W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [border_matrix_construction, of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem modified_matrix_first_col {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (fun i ↦ (border_matrix_construction r W i 0 : ℝ)) = Fin.cons 1 0 := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [border_matrix_construction]

private theorem modified_matrix_succ_col {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (j : Fin g) :
    (fun i ↦ (border_matrix_construction r W i j.succ : ℝ)) = Fin.cons (r j : ℝ) (fun i ↦ (W i j : ℝ)) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [border_matrix_construction]

private theorem exists_minimal_diagonal_product_posdef {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∀ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det → ∀ k,
        congruent_transform Y U 0 0 ≤ congruent_transform Y V k k := by
  classical
  obtain ⟨K, hK⟩ := integer_points_bounded hY (Y 0 0)
  let f : (Fin (g + 1) → ℤ) → ℝ := fun v ↦ (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ))
  have hcol : ∀ (V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) k,
      congruent_transform Y V k k = f (fun i ↦ V i k) := fun V k ↦ congruent_transform_entry Y V k k
  let T : Set (Fin (g + 1) → ℤ) :=
    {v | (∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ ∃ k, (fun i ↦ V i k) = v) ∧
      f v ≤ Y 0 0}
  have hT : T.Finite := (Set.finite_Icc (fun _ ↦ -K) (fun _ ↦ K)).subset fun v boolean_component_weight ↦
    ⟨fun i ↦ neg_le_of_abs_le (hK v boolean_component_weight.2 i), fun i ↦ le_of_abs_le (hK v boolean_component_weight.2 i)⟩
  have h1 : congruent_transform Y 1 0 0 = Y 0 0 := by simp [congruent_transform]
  have kernel_nonzero : hT.toFinset.Nonempty := ⟨fun i ↦ (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) i 0, by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨1, by simp, 0, rfl⟩, by rw [← hcol, h1]⟩⟩
  obtain ⟨v₀, hv₀, exists_orthogonal_nilpotent_element⟩ := hT.toFinset.exists_min_image f kernel_nonzero
  rw [Set.Finite.mem_toFinset] at hv₀
  obtain ⟨⟨V₀, v_bound, k₀, rfl⟩, hle⟩ := hv₀
  refine ⟨V₀.submatrix id (Equiv.swap 0 k₀), ?_, fun V hV k ↦ ?_⟩
  · rw [det_permute']
    refine IsUnit.mul ?_ v_bound
    simp
  · have h0 : congruent_transform Y (V₀.submatrix id (Equiv.swap 0 k₀)) 0 0 = f (fun i ↦ V₀ i k₀) := by
      rw [transform_commutes_with_submatrix_permutation, submatrix_apply, Equiv.swap_apply_left, hcol]
    rw [h0, hcol]
    by_cases boolean_component_weight : f (fun i ↦ V i k) ≤ Y 0 0
    · exact exists_orthogonal_nilpotent_element _ ((Set.Finite.mem_toFinset hT).2 ⟨⟨V, hV, k, rfl⟩, boolean_component_weight⟩)
    · exact hle.trans (le_of_not_ge boolean_component_weight)

private theorem inductive_step_lattice_bound {g : ℕ} {C : ℝ}
    (hA : ∀ S : Matrix (Fin g) (Fin g) ℝ, S.PosDef →
      ∃ W : Matrix (Fin g) (Fin g) ℤ, IsUnit W.det ∧ ∏ i, congruent_transform S W i i ≤ C * S.det)
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∏ i, congruent_transform Y U i i ≤ (4 / 3) ^ g * C * Y.det := by
  classical
  obtain ⟨U₁, hU₁, exists_orthogonal_nilpotent_element⟩ := exists_minimal_diagonal_product_posdef hY
  set Y₁ := congruent_transform Y U₁ with h_congruence_3
  have pos_def_preserved : Y₁.PosDef := pos_def_preserved_under_integer_transform hY hU₁
  have hsymm : Y₁ᵀ = Y₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact pos_def_preserved.isHermitian.eq
  set a := Y₁ 0 0 with a_norm_sq
  have ha : 0 < a := pos_def_preserved.diag_pos
  set S := schur_complement_gaussian_theta_transformations_2 Y₁ with h_s_def_3
  have hS : S.PosDef := schur_complement_posdef pos_def_preserved
  obtain ⟨W, hW, H_product_rule⟩ := hA S hS
  set β : Fin g → ℝ := fun j ↦ (∑ k, Y₁ 0 k.succ * (W k j : ℝ)) / a with hβ
  set r : Fin g → ℤ := fun j ↦ -round (β j) with hr
  set V := border_matrix_construction r W with h_eval_2
  have hV : IsUnit V.det := by rw [h_eval_2, modified_matrix_det_eq]; exact hW
  have hUV : IsUnit (U₁ * V).det := by rw [det_mul]; exact hU₁.mul hV
  have gram_det_result : congruent_transform Y (U₁ * V) = congruent_transform Y₁ V := congruent_transform_mul_assoc Y U₁ V
  have h0 : congruent_transform Y₁ V 0 0 = a := by
    rw [congruent_transform_entry, modified_matrix_first_col, block_decomposition_quadratic_form hsymm ha.ne']
    simp [a_norm_sq]
  have hsucc : ∀ j, congruent_transform Y₁ V j.succ j.succ = a * ((r j : ℝ) + β j) ^ 2 + congruent_transform S W j j := by
    intro j
    rw [congruent_transform_entry, modified_matrix_succ_col, block_decomposition_quadratic_form hsymm ha.ne',
      congruent_transform_entry]
  have hq : ∀ j, ((r j : ℝ) + β j) ^ 2 ≤ 1 / 4 := by
    intro j
    have h := abs_sub_round (β j)
    have h' : |(r j : ℝ) + β j| ≤ 1 / 2 := by
      rw [hr]; push_cast; rw [neg_add_eq_sub]; exact h
    nlinarith [abs_nonneg ((r j : ℝ) + β j), sq_abs ((r j : ℝ) + β j)]
  have hs : ∀ j, 0 < congruent_transform S W j j := fun j ↦ (pos_def_preserved_under_integer_transform hS hW).diag_pos
  have hdiag : ∀ j, congruent_transform Y₁ V j.succ j.succ ≤ 4 / 3 * congruent_transform S W j j := by
    intro j
    have hm := exists_orthogonal_nilpotent_element (U₁ * V) hUV j.succ
    rw [gram_det_result, hsucc] at hm
    rw [hsucc]
    nlinarith [hq j, hs j]
  have congruent_transform_nonneg : ∀ j : Fin g, 0 ≤ congruent_transform Y₁ V j.succ j.succ := by
    intro j; rw [hsucc]; nlinarith [hs j, sq_nonneg ((r j : ℝ) + β j)]
  refine ⟨U₁ * V, hUV, ?_⟩
  rw [gram_det_result, Fin.prod_univ_succ, h0]
  have h_det_factor : Y.det = a * S.det := by
    rw [← congruent_transform_det_preserved Y hU₁, ← h_congruence_3, determinant_schur_complement hsymm ha.ne']
  have hle : ∏ j : Fin g, congruent_transform Y₁ V j.succ j.succ ≤ (4 / 3) ^ g * (C * S.det) := by
    calc ∏ j : Fin g, congruent_transform Y₁ V j.succ j.succ
        ≤ ∏ j : Fin g, (4 / 3 * congruent_transform S W j j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ congruent_transform_nonneg j) (fun j _ ↦ hdiag j)
      _ = (4 / 3) ^ g * ∏ j : Fin g, congruent_transform S W j j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 / 3) ^ g * (C * S.det) := by gcongr
  rw [h_det_factor]
  calc a * ∏ j : Fin g, congruent_transform Y₁ V j.succ j.succ ≤ a * ((4 / 3) ^ g * (C * S.det)) := by
        gcongr
    _ = (4 / 3) ^ g * C * (a * S.det) := by ring


private theorem triangular_number_identity (g : ℕ) :
    (g + 1) * (g + 1 - 1) / 2 = g + g * (g - 1) / 2 := by
  rw [Nat.add_sub_cancel]
  cases g with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    omega

private theorem constant_recurrence (g : ℕ) :
    mahler_measure_bound_height_discriminant_degree_bounds (g + 1) = (4 / 3) ^ g * mahler_measure_bound_height_discriminant_degree_bounds g := by
  rw [mahler_measure_bound_height_discriminant_degree_bounds, mahler_measure_bound_height_discriminant_degree_bounds, triangular_number_identity, pow_add]

theorem main_result_gaussian_theta_transformations_3 : mahler_measure_bound_conjecture := by
  intro g
  refine ⟨by unfold mahler_measure_bound_height_discriminant_degree_bounds; positivity, ?_⟩
  induction g with
  | zero => exact fun Y _ ↦ ⟨1, by simp, by simp [mahler_measure_bound_height_discriminant_degree_bounds]⟩
  | succ g ih =>
    intro Y hY
    rw [constant_recurrence]
    exact inductive_step_lattice_bound ih hY

end bounded_height_framework.gaussian_theta_transformations

