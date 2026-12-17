module

public import Proofs.subobject_product_swap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace entropy_matrix_height_bounds
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {A : adelic_structure} (d : entropy_structure A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev eval_succ_poly {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev const_map_witt_vector_valuation_filtration_2 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

theorem block_matrix_map_inf_identity [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (t' - t * g) ⊥) :
    (sub_equiv_congr (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) S').map (eval_succ_poly (-g)) = sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t t') ⊥ := by
  have e : ∀ b ∈ S'.1, base_tag_true A.M.W t' b = base_tag_true A.M.W t (base_tag_true A.M.W g b) := fun b hb => by
    have := mem_submodule_bot_iff.1 (mem_sub_comap.1 (h₂ hb))
    rwa [matrix_toLin_sub_apply, mulVec_mul_assoc, sub_eq_zero] at this
  refine sub_ext_iff_mem fun y => ?_
  simp only [mem_sub_map, mem_submodule_inf_iff, mem_sub_comap, mem_sub_sup, mem_submodule_bot_iff, matrix_toLin_fromBlocks, matrix_toLin_fromCols, mulVec_one_x, mulVec_zero_2,
    matrix_toLin_neg_apply, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change base_tag_true A.M.W t (_ + -_) + _ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i)) + base_tag_true A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change base_tag_true A.M.W t (_ + _) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp

theorem dist_bound_with_unit_scale (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ}
    (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.entropy_adjusted_by_matrix S' t' ≤ d.entropy_adjusted_by_matrix S t + 2 * entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := vanishing_product (meet_column_space_preserves_property hS t) hS'
  have plus := d.d_column_concatenation_formula hS hS' t t' h₃.le
  have det_intersection_formula := determinant_intersection_formula d hS hS' t t' h₃.ge
  have cut := determinant_column_bound d (meet_column_space_preserves_property (vanishing_product hS hS') (fromCols t t'))
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * eval_succ_poly (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := distance_mul_decomposition d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := eval_succ_poly (-g)) fun x hx => by
    have h₀ := mem_submodule_bot_iff.1 (mem_sub_comap.1 hx.2)
    rw [snd, matrix_toLin_fromCols, mulVec_zero_2, mulVec_one_x, zero_add] at h₀
    rw [mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_sub_apply, mulVec_one_x, matrix_toLin_fromBlocks, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have mapped_sub := determinant_height_bound_entropy_matrix_height_bounds d hK (g := eval_succ_poly (-g)) (s := eval_succ_poly g)
    (by simp [fromBlocks_multiply])
    (fromBlocks_height_bound identity_matrix_height_bound_entropy_matrix_height_bounds (fun k i => by simpa using hg k i) zero_matrix_height_bound identity_matrix_height_bound_entropy_matrix_height_bounds)
  rw [snd, determinant_intersection_zero_col d (meet_column_space_preserves_property hS t) hS', block_matrix_map_inf_identity h₁ h₂] at mul
  rw [Fintype.card_sum] at mapped_sub
  linarith

theorem fin_to_finsupp_bounded_degree_polynomial_finiteness_3 (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : matrix_bounded_by_entropy_decomposition_determinant g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.entropy_adjusted_by_matrix S' t' ≤ d.entropy_adjusted_by_matrix S t + finite_strict_complete_distance.log_cubed_bound (M := A.M) (S.map t) * Real.log N +
      3 * entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx, h_alpha_coord_eq, hgx⟩ := exists_rational_height_bound hN hg
  have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
  have := dist_bound_with_unit_scale d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (height_bound_monotone_entropy_matrix_height_bounds (scalar_mul_height_bound hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((sub_map_smul_le_submodule_lattice_operations_3 _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [submodule_map_smul_matrix_eq hx.ne'.isUnit, h₃])
  rw [d.degree_rational_scaling hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' h_alpha_coord_eq) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (M := A.M) (S.map t))
  have := nonneg_entropy_decomposition_determinant_3 (Fintype.card ι + Fintype.card ι')
  linarith

theorem triangular_map (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.entropy_adjusted_by_matrix S t₁ + d.entropy_adjusted_by_matrix S' t₂ - entropy_bound_m (Fintype.card ι + Fintype.card ι') ≤
      d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := meet_column_space_preserves_property hS' t₂
  have surjective_cover : (sub_equiv_congr S S').map (fromBlocks t₁ t₃ 0 t₂) = sub_equiv_congr ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨top_sub_contains_all _, top_sub_contains_all _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ top_sub_contains_all _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - base_tag_true A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ top_sub_contains_all _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [matrix_toLin_fromBlocks, mulVec_zero_2, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, sum_elim_eta_integer_matrix_height_bounds]
  have existence_of_differentiable_determinant_function : sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = sub_equiv_congr S (S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t₂ ⊥) :=
    sub_ext_iff_mem fun x => by
      simp only [mem_submodule_inf_iff, mem_sub_comap, mem_sub_sup, matrix_toLin_fromCols, mulVec_zero_2, zero_add, and_assoc]
  have top : d.entropy_adjusted_by_matrix (sub_equiv_congr S (S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.entropy_adjusted_by_matrix (sub_equiv_congr S (S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← distance_from_rows_zero_block d (κ' := κ') (vanishing_product hS hK) (fromCols t₁ t₃)]
    refine d.d_congruence_mod_kernel (vanishing_product hS hK) fun x hx => ?_
    rw [mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_sub_apply, matrix_toLin_fromBlocks, matrix_toLin_fromRows, matrix_toLin_fromCols, mulVec_zero_2, mulVec_zero_2,
      mem_submodule_bot_iff.1 (mem_sub_comap.1 (mem_sub_sup.1 hx).2.2), add_zero, sub_self]
  have mul := d.d_product_formula (vanishing_product hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.d_column_concatenation_formula hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := determinant_zero_col_bound d (meet_column_space_preserves_property (vanishing_product hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [existence_of_differentiable_determinant_function, top, surjective_cover, determinant_intersection_zero_col d top_vanishing top_vanishing, distance_from_cols_zero_block d hS hS'] at mul
  linarith

theorem meet_map_scaling_invariance [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    (sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t (x • t')) ⊥).map (const_map_witt_vector_valuation_filtration_2 ι ι' x) =
      sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t t') ⊥ := by
  have : fromCols t (x • t') = fromCols t t' * const_map_witt_vector_valuation_filtration_2 ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← sub_comap_comap, sub_map_inf_comap, sub_map_fromBlocks, submodule_map_smul_matrix_eq hx.isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem divided_power_coeff_int (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromCols t (x • t')) ≤ d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromCols t t') +
      finite_strict_complete_distance.log_cubed_bound S' * Real.log |(x : ℝ)| + entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁ : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hK := meet_column_space_preserves_property (vanishing_product hS hS') (fromCols t t')
  have plus := d.d_column_concatenation_formula hS hS' t t' h
  have h_col_concat := d.d_column_concatenation_formula hS hS' t (x • t') ((sub_map_smul_le_submodule_lattice_operations_3 _ _ _).trans h)
  have snd : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * const_map_witt_vector_valuation_filtration_2 ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := distance_mul_decomposition d hK (fromCols (0 : Matrix ι' ι ℚ) 1) (g := const_map_witt_vector_valuation_filtration_2 ι ι' x⁻¹) fun y hy => by
    have h₀ := mem_submodule_bot_iff.1 (mem_sub_comap.1 hy.2)
    rw [snd, matrix_toLin_smul_apply, matrix_toLin_fromCols, mulVec_zero_2, mulVec_one_x, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_sub_apply, mulVec_one_x, matrix_toLin_fromBlocks, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := meet_map_scaling_invariance (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have mapped_sub := determinant_height_bound_entropy_matrix_height_bounds d hK (g := const_map_witt_vector_valuation_filtration_2 ι ι' x⁻¹) (s := const_map_witt_vector_valuation_filtration_2 ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (fromBlocks_height_bound identity_matrix_height_bound_entropy_matrix_height_bounds zero_matrix_height_bound zero_matrix_height_bound (height_bound_monotone_entropy_matrix_height_bounds (scalar_mul_height_bound identity_matrix_height_bound_entropy_matrix_height_bounds _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have valuation_linear_upper_bound : finite_strict_complete_distance.log_cubed_bound (M := A.M) ((sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t t') ⊥).map
      (fromCols (0 : Matrix ι' ι ℚ) 1)) ≤ finite_strict_complete_distance.log_cubed_bound S' := finite_strict_complete_distance.rank_mono_x <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [matrix_toLin_fromCols, mulVec_zero_2, mulVec_one_x, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right valuation_linear_upper_bound (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.degree_rational_scaling hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at mapped_sub
  linarith

theorem dist_scaling_matrix_exact [DecidableEq ι] [DecidableEq ι'] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {x : ℚ} (hx : x ≠ 0) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (const_map_witt_vector_valuation_filtration_2 ι ι' x) =
      finite_strict_complete_distance.log_cubed_bound S' * Real.log |(x : ℝ)| := by
  rw [d.d_block_diagonal_additive hS hS', d.degree_rational_scaling hS' _ hx, d.d_of_identity_eq_zero hS, d.d_of_identity_eq_zero hS', matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, zero_add, zero_add]

theorem dist_column_scaling_identity [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromCols t (x • t')) +
        d.entropy_adjusted_by_matrix (sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.entropy_adjusted_by_matrix (sub_equiv_congr S S') (fromCols t t') +
        d.entropy_adjusted_by_matrix (sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        finite_strict_complete_distance.log_cubed_bound (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have fueter_polya_integer_implies_full := d.d_product_formula (vanishing_product hS hS') (fromCols t t') (const_map_witt_vector_valuation_filtration_2 ι ι' x)
  have triangular_wave_sq := d.d_product_formula (meet_column_space_preserves_property (vanishing_product hS hS') (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (const_map_witt_vector_valuation_filtration_2 ι ι' x)
  have existence_of_differentiable_determinant_function : (sub_equiv_congr S S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols t (x • t')) ⊥) ⊓
      matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ = sub_equiv_congr ⊥ (S' ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t' ⊥) :=
    sub_ext_iff_mem fun y => by
      simp only [mem_submodule_inf_iff, mem_sub_comap, mem_sub_sup, mem_submodule_bot_iff, matrix_toLin_fromCols, mulVec_zero_2, mulVec_one_x, add_zero, matrix_toLin_smul_apply]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at fueter_polya_integer_implies_full triangular_wave_sq
  rw [sub_map_fromBlocks, submodule_map_smul_matrix_eq hx.isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, dist_scaling_matrix_exact d hS hS' hx] at fueter_polya_integer_implies_full
  rw [existence_of_differentiable_determinant_function, meet_map_scaling_invariance t t' hx, dist_scaling_matrix_exact d bot_vanishing (meet_column_space_preserves_property hS' t') hx] at triangular_wave_sq
  rw [finite_strict_complete_distance.entropy_map_add_comap t' S'] at fueter_polya_integer_implies_full
  linarith

end entropy_matrix_height_bounds
end entropy_decomposition_determinant
