module

public import Proofs.submodule_reindex_swap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace entropy_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev apply_equiv_x {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev sup_of_scaled_elements (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

private theorem upper_triangular_inverse [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    apply_equiv_x g * apply_equiv_x (-g) = 1 := by
  simp [apply_equiv_x, fromBlocks_multiply, ← fromBlocks_one]

private theorem diagonal_scaling_inverse [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    sup_of_scaled_elements ι ι' x * sup_of_scaled_elements ι ι' x⁻¹ = 1 := by
  simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx, ← fromBlocks_one]

private theorem from_cols_scaling_identity [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (x : ℚ) : fromCols t t' * sup_of_scaled_elements ι ι' x = fromCols t (x • t') := by
  simp [fromCols_mul_fromBlocks]

private theorem lattice_map_scaling_invariant [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    (finsum_is_O_of_each_is_O S S').map (sup_of_scaled_elements ι ι' x) = finsum_is_O_of_each_is_O S S' := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromBlocks_eq_prod, map_smul_eq_map hx.isUnit, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

theorem lattice_intersection_map_identity [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' - t * g) ⊥) :
    (finsum_is_O_of_each_is_O (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) S').map (apply_equiv_x (-g)) =
      finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t t') ⊥ := by
  have hg : ∀ v ∈ S'.1, multiplicative_action_instance A.M.W g v ∈ S.1 := fun v boolean_component_weight => h₁ ⟨v, boolean_component_weight, rfl⟩
  have ht : ∀ v ∈ S'.1, multiplicative_action_instance A.M.W t' v = multiplicative_action_instance A.M.W t (multiplicative_action_instance A.M.W g v) := fun v boolean_component_weight => by
    have := mem_bot_iff_x.1 (mem_preimage_iff_x.1 (h₂ boolean_component_weight))
    rwa [matrix_vec_mul_sub, action_composition_group_action_height_bounds_2, sub_eq_zero] at this
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (by simpa using upper_triangular_inverse (-g)) (upper_triangular_inverse g)]
  refine sub_ext_submodule_lattice_operations fun z => ?_
  simp only [mem_preimage_iff_x, submodule_inf_membership, mem_sub_sup, mem_bot_iff_x, block_diag_matrix_vec, matrix_vec_mul_fromCols, gl_rep_one,
    graded_map_preserves_zero, zero_add, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hu, hu0⟩, boolean_component_weight⟩
    have h := S.1.sub_mem hu (hg _ boolean_component_weight)
    rw [add_sub_cancel_right] at h
    exact ⟨⟨h, boolean_component_weight⟩, by rwa [ht _ boolean_component_weight, ← map_add]⟩
  · rintro ⟨⟨hu, boolean_component_weight⟩, h0⟩
    exact ⟨⟨S.1.add_mem hu (hg _ boolean_component_weight), by rwa [map_add, ← ht _ boolean_component_weight]⟩, boolean_component_weight⟩

theorem distance_bound_unit_determinant (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.entropy_adjusted_by_matrix S' t' ≤ d.entropy_adjusted_by_matrix S t + 2 * entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := inf_col_submodule_preserves_property hS t
  have k_subset_s := good_closed_under_sum_type hK hS'
  have hp : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * apply_equiv_x (-g) = fromCols 0 1 := by
    simp [apply_equiv_x, fromCols_mul_fromBlocks]
  have hfix := rank_multiplicative_decomposition d k_subset_s (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ))
    (g := apply_equiv_x (-g)) (by
      rw [hp]
      intro z hz
      rw [submodule_inf_membership, mem_preimage_iff_x, mem_bot_iff_x, matrix_vec_mul_fromCols, graded_map_preserves_zero, zero_add, gl_rep_one] at hz
      rw [mem_preimage_iff_x, mem_bot_iff_x, matrix_vec_mul_sub, gl_rep_one, block_diag_matrix_vec, hz.2]
      have h0 : ∀ k, z (.inr k) = 0 := fun k => congrFun hz.2 k
      funext k
      cases k <;> simp [h0])
  rw [hp, lattice_intersection_map_identity h₁ h₂, rank_join_zero_identity_eq_zero d hK hS'] at hfix
  have h_zero_locus_prop := inverse_matrix_bound d k_subset_s (upper_triangular_inverse g)
    (norm_bound_from_blocks norm_bound_identity_matrix (fun k i => by simpa using hg k i) norm_bound_zero_matrix norm_bound_identity_matrix)
  have det_function_exists := d.column_concatenation_height_formula hS hS' t t' h₃.le
  have eval_zc_chi := rank_join_subtraction_formula d hS hS' t t' h₃.ge
  have hfst := rank_bound_identity_cols d (inf_col_submodule_preserves_property (good_closed_under_sum_type hS hS') (fromCols t t'))
  rw [Fintype.card_sum] at h_zero_locus_prop
  linarith

theorem monomial_two_var (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} {N : ℝ} (hN : 0 < N) (hg : matrix_bounded_by_entropy_decomposition_determinant g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.entropy_adjusted_by_matrix S' t' ≤ d.entropy_adjusted_by_matrix S t + finite_strict_complete_distance.theta_log_map (M := A.M) (S.map t) * Real.log N +
      3 * entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx0, h_alpha_coord_eq, hgx⟩ := exists_rational_norm_bound hN hg
  have hxR : (0 : ℝ) < x := Rat.cast_pos.2 hx0
  have hg₁ : matrix_bounded_by_entropy_decomposition_determinant (x⁻¹ • g) 1 := norm_bound_mono (norm_bound_smul_entropy_matrix_height_bounds hgx x⁻¹) (le_of_eq (by
    rw [Rat.cast_inv, abs_inv, abs_of_pos hxR, inv_mul_cancel₀ hxR.ne']))
  have key := distance_bound_unit_determinant d hS hS' (t := x • t) hg₁
    (by rwa [map_smul_eq_map (inv_ne_zero hx0.ne').isUnit])
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul])
    (by rwa [map_smul_eq_map hx0.ne'.isUnit])
  rw [d.height_scalar_mult_height_and_prime_bounds hS t hx0.ne', abs_of_pos hxR] at key
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hxR h_alpha_coord_eq) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (M := A.M) (S.map t))
  linarith [nonneg_something (Fintype.card ι + Fintype.card ι')]

theorem three_way_shifted_sum (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ}
    (t₃ : Matrix κ ι' ℚ) (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.entropy_adjusted_by_matrix S t₁ + d.entropy_adjusted_by_matrix S' t₂ - entropy_bound_m (Fintype.card ι + Fintype.card ι') ≤
      d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK₂ := inf_col_submodule_preserves_property hS' t₂
  have hSK := good_closed_under_sum_type hS hK₂
  have existence_of_differentiable_determinant_function : finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ =
      finsum_is_O_of_each_is_O S (S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t₂ ⊥) := sub_ext_submodule_lattice_operations fun x => by
    simp only [submodule_inf_membership, mem_preimage_iff_x, mem_sub_sup, matrix_vec_mul_fromCols, graded_map_preserves_zero, zero_add, and_assoc]
  have mul_support_subset : (finsum_is_O_of_each_is_O S S').map (fromBlocks t₁ t₃ 0 t₂) = finsum_is_O_of_each_is_O (⊤ : A.M.Sub κ) (⊤ : A.M.Sub κ') := by
    refine sub_ext_submodule_lattice_operations fun y => ⟨fun _ => ⟨mem_top_submodule_lattice_operations_2 _, mem_top_submodule_lattice_operations_2 _⟩, fun _ => ?_⟩
    obtain ⟨b, hb, prime_bound⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := by rw [h₂]; exact mem_top_submodule_lattice_operations_2 _
    obtain ⟨a, ha, idempotent_commutes_with_a⟩ : (fun k => y (.inl k)) - multiplicative_action_instance A.M.W t₃ b ∈ (S.map t₁).1 := by
      rw [h₁]; exact mem_top_submodule_lattice_operations_2 _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext k
    cases k <;> simp [block_diag_matrix_vec, graded_map_preserves_zero, idempotent_commutes_with_a, prime_bound]
  have hmul := d.matrix_product_height_identity (good_closed_under_sum_type hS hS') (fromCols (0 : Matrix κ' κ ℚ) (1 : Matrix κ' κ' ℚ))
    (fromBlocks t₁ t₃ 0 t₂)
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add] at hmul
  rw [rank_join_zero_cols_eq_tprime d hS hS', existence_of_differentiable_determinant_function, mul_support_subset, rank_join_zero_identity_eq_zero d top_submodule_is_good top_submodule_is_good] at hmul
  have hcong : d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S (S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S (S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [d.height_congruent_mod_submodule hSK (t' := fromRows (fromCols t₁ t₃) (0 : Matrix κ' (ι ⊕ ι') ℚ)),
      rank_zero_rows_ignored d hSK]
    intro z hz
    rw [mem_sub_sup, submodule_inf_membership, mem_preimage_iff_x, mem_bot_iff_x] at hz
    rw [mem_preimage_iff_x, mem_bot_iff_x, matrix_vec_mul_sub, block_diag_matrix_vec, matrix_toLin_fromRows, matrix_vec_mul_fromCols]
    funext k
    cases k <;> simp [graded_map_preserves_zero, hz.2.2]
  have det_function_exists := d.column_concatenation_height_formula hS hK₂ t₁ t₃ (by rw [h₁]; exact le_top)
  have hsnd := rank_bound_zero_identity_cols d (inf_col_submodule_preserves_property hSK (fromCols t₁ t₃))
  linarith

theorem lattice_map_scaling_intersection_identity [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    (finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t (x • t')) ⊥).map (sup_of_scaled_elements ι ι' x) =
      finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t t') ⊥ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (diagonal_scaling_inverse hx) (by simpa using diagonal_scaling_inverse (inv_ne_zero hx))]
  refine sub_ext_submodule_lattice_operations fun z => ?_
  simp only [mem_preimage_iff_x, submodule_inf_membership, mem_sub_sup, mem_bot_iff_x, block_diag_matrix_vec, matrix_vec_mul_fromCols, gl_rep_one,
    graded_map_preserves_zero, matrix_vec_mul_smul, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, map_smul, smul_smul,
    inv_mul_cancel₀ hx, one_smul, Submodule.smul_mem_iff _ (inv_ne_zero hx)]

theorem scaled_matrix (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S') (fromCols t (x • t')) ≤ d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S') (fromCols t t') +
      finite_strict_complete_distance.theta_log_map S' * Real.log |(x : ℝ)| + entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hX := good_closed_under_sum_type hS hS'
  have hinv : matrix_bounded_by_entropy_decomposition_determinant (sup_of_scaled_elements ι ι' x⁻¹) 1 := norm_bound_from_blocks norm_bound_identity_matrix norm_bound_zero_matrix norm_bound_zero_matrix
    (norm_bound_mono (norm_bound_smul_entropy_matrix_height_bounds norm_bound_identity_matrix x⁻¹) (by
      rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)))
  have hK := inf_col_submodule_preserves_property hX (fromCols t (x • t'))
  have e := d.matrix_product_height_identity hK (sup_of_scaled_elements ι ι' x⁻¹) (sup_of_scaled_elements ι ι' x)
  rw [(by simpa using diagonal_scaling_inverse (inv_ne_zero hx0) : sup_of_scaled_elements ι ι' x⁻¹ * sup_of_scaled_elements ι ι' x = 1),
    d.height_identity_matrix_zero hK, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, inf_bot_eq, d.height_trivial_submodule_zero bottom_submodule_is_good (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 _)] at e
  have diag_conjugator_low_eigenvalue := inverse_matrix_bound d (good_closed_under_matrix_map (sup_of_scaled_elements ι ι' x) hK) (diagonal_scaling_inverse hx0) hinv
  have hmul := d.matrix_product_height_identity hX (fromCols t t') (sup_of_scaled_elements ι ι' x)
  rw [from_cols_scaling_identity, lattice_map_scaling_invariant hx0, sup_of_scaled_elements, d.height_block_diagonal_additive_height_and_prime_bounds hS hS', d.height_identity_matrix_zero hS,
    d.height_scalar_mult_height_and_prime_bounds hS' _ hx0, d.height_identity_matrix_zero hS',
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, zero_add, zero_add] at hmul
  rw [Fintype.card_sum] at diag_conjugator_low_eigenvalue
  linarith

theorem distance_diagonal_scaling_exact [DecidableEq ι] [DecidableEq ι'] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {x : ℚ}
    (hx : x ≠ 0) :
    d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S') (sup_of_scaled_elements ι ι' x) =
      finite_strict_complete_distance.theta_log_map S' * Real.log |(x : ℝ)| := by
  rw [sup_of_scaled_elements, d.height_block_diagonal_additive_height_and_prime_bounds hS hS', d.height_identity_matrix_zero hS, d.height_scalar_mult_height_and_prime_bounds hS' _ hx, d.height_identity_matrix_zero hS', matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self,
    zero_add, zero_add]

theorem height_column_scaling_identity [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S') (fromCols t (x • t')) +
        d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S') (fromCols t t') +
        d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t t') ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        finite_strict_complete_distance.theta_log_map (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hX := good_closed_under_sum_type hS hS'
  have h1 := d.matrix_product_height_identity hX (fromCols t t') (sup_of_scaled_elements ι ι' x)
  rw [from_cols_scaling_identity, lattice_map_scaling_invariant hx, distance_diagonal_scaling_exact d hS hS' hx] at h1
  have existence_of_differentiable_determinant_function : finsum_is_O_of_each_is_O S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t (x • t')) ⊥ ⊓
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ =
        finsum_is_O_of_each_is_O (⊥ : A.M.Sub ι) (S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t' ⊥) := by
    refine sub_ext_submodule_lattice_operations fun z => ?_
    simp only [submodule_inf_membership, mem_preimage_iff_x, mem_sub_sup, mem_bot_iff_x, matrix_vec_mul_fromCols, gl_rep_one, graded_map_preserves_zero, matrix_vec_mul_smul,
      add_zero]
    constructor
    · rintro ⟨⟨⟨-, boolean_component_weight⟩, h0⟩, hu⟩
      simp_all
    · rintro ⟨hu, boolean_component_weight, h0⟩
      simp_all
  have h2 := d.matrix_product_height_identity (inf_col_submodule_preserves_property hX (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (sup_of_scaled_elements ι ι' x)
  rw [from_cols_scaling_identity, smul_zero, existence_of_differentiable_determinant_function, lattice_map_scaling_intersection_identity t t' hx,
    distance_diagonal_scaling_exact d bottom_submodule_is_good (inf_col_submodule_preserves_property hS' t') hx] at h2
  linear_combination h1 + h2 + Real.log |(x : ℝ)| * finite_strict_complete_distance.rank_map_decomposition (M := A.M) t' S'
end entropy_matrix_height_bounds
end entropy_decomposition_determinant
