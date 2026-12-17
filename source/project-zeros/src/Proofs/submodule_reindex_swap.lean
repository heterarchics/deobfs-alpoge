module

public import Proofs.entropy_degree_bounds
public import Proofs.empty_module_8

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace entropy_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

private theorem equiv_reindex_apply (e : ι ≃ κ) (y : ι → A.M.W) :
    base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) y = fun k => y (e.symm k) := by
  funext k
  rw [mulVec_apply_x, Finset.sum_eq_single (e.symm k)
    (fun i _ h => by simp [equivalence_permutation_matrix, Equiv.apply_eq_iff_eq_symm_apply, h]) (by simp)]
  simp [equivalence_permutation_matrix]

theorem mem_reindex_iff_comp {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (equiv_index e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.trans ⟨?_, fun h => ⟨_, h, by rw [equiv_reindex_apply]; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [equiv_reindex_apply] using hy
theorem pi_mem_iff_forall {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (matrix_step_filtration_foundations.singletons_iInf U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 :=
  matrix_step_filtration_foundations.pi_mem_iff_forall U x
omit [Fintype ι] [Fintype ι'] in
theorem sum_elim_inl_inr_eq_id {W : Type} (x : ι ⊕ ι' → W) :
    Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | i) <;> rfl
abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := equiv_index (Equiv.sumComm ι ι') X

theorem swap_prod_sub_symm (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (add_bounded_sub_properties S S') = add_bounded_sub_properties S' S := by
  ext x
  simp only [swap, mem_reindex_iff_comp, mem_sub_sup]
  exact and_comm
theorem swap_prod_sub_inf_compat (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (add_bounded_sub_properties S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t t') ⊥) =
      add_bounded_sub_properties S' S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t' t) ⊥ := by
  ext x
  simp only [swap, mem_reindex_iff_comp, submodule_inf_carrier, Submodule.mem_inf, mem_sub_sup, mem_preimage_iff_x, sub_bot_coe,
    Submodule.mem_bot, matrix_vec_mul_fromCols]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> exact ⟨⟨h₂, h₁⟩, by rwa [add_comm]⟩
theorem inf_col_submodule_preserves_property {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) :
    A.sub_module_closure_inductive (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) :=
  good_closed_under_meet hS (good_closed_under_matrix_preimage t bottom_submodule_is_good)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem norm_bound_from_blocks {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ}
    {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : matrix_bounded_by_entropy_decomposition_determinant a N) (hb : matrix_bounded_by_entropy_decomposition_determinant b N) (hc : matrix_bounded_by_entropy_decomposition_determinant c N) (he : matrix_bounded_by_entropy_decomposition_determinant e N) :
    matrix_bounded_by_entropy_decomposition_determinant (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]
omit [Fintype ι] [Fintype κ] in
theorem norm_bound_zero_matrix : matrix_bounded_by_entropy_decomposition_determinant (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp
omit [Fintype ι] in
theorem norm_bound_identity_matrix [DecidableEq ι] : matrix_bounded_by_entropy_decomposition_determinant (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
theorem norm_bound_smul_entropy_matrix_height_bounds {g : Matrix κ ι ℚ} {N : ℝ} (hg : matrix_bounded_by_entropy_decomposition_determinant g N) (x : ℚ) :
    matrix_bounded_by_entropy_decomposition_determinant (x • g) (|(x : ℝ)| * N) := fun k i => by
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)
omit [Fintype ι] [Fintype κ] in
theorem norm_bound_mono {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : matrix_bounded_by_entropy_decomposition_determinant g N) (h : N ≤ N') : matrix_bounded_by_entropy_decomposition_determinant g N' :=
  fun k i => (hg k i).trans h
theorem exists_rational_norm_bound {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : matrix_bounded_by_entropy_decomposition_determinant g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ matrix_bounded_by_entropy_decomposition_determinant g x := by
  obtain ⟨q, hq, h_rat_between⟩ := exists_rat_btwn hN
  by_cases kernel_nonzero_2 : Nonempty (κ × ι)
  · obtain ⟨p, -, hp⟩ := Finset.univ.exists_max_image (fun p : κ × ι => |g p.1 p.2|)
      (Finset.univ_nonempty_iff.2 kernel_nonzero_2)
    refine ⟨max q |g p.1 p.2|, lt_max_of_lt_left (by exact_mod_cast hq), ?_, fun k i => ?_⟩
    · push_cast
      exact max_le h_rat_between.le (hg p.1 p.2)
    · push_cast
      exact le_max_of_le_right (by exact_mod_cast hp (k, i) (Finset.mem_univ _))
  · exact ⟨q, by exact_mod_cast hq, h_rat_between.le, fun k i => (kernel_nonzero_2 ⟨(k, i)⟩).elim⟩
theorem log_two_lower_bound_entropy_matrix_height_bounds_3 (m : ℕ) : m * Real.log 2 ≤ entropy_bound_m m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [entropy_bound_m]
  unfold entropy_bound_m
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by linarith)
theorem sparse_matrix_log_bound (g : Matrix ι ι ℤ) : row_support_log_sum g ≤ entropy_bound_m (Fintype.card ι) := by
  unfold row_support_log_sum entropy_bound_m
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (2 * Fintype.card ι)) fun k _ => ?_).trans
    (by rw [Finset.card_univ, nsmul_eq_mul])
  have h₁ : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have h₂ : ∀ s : Finset ι, (1 + s.card : ℝ) ≤ 2 * Fintype.card ι := fun s => by
    have : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast s.card_le_univ
    linarith
  exact Real.log_le_log (by positivity) (h₂ _)
theorem log_determinant_le_log_norm {g : Matrix κ ι ℚ} (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) :
    Real.log (matrix_max_abs_entry (clear_denominators_matrix g)) ≤ Real.log (product_of_denominators_entropy_decomposition_determinant g) := by
  have hle : matrix_max_abs_entry (clear_denominators_matrix g) ≤ product_of_denominators_entropy_decomposition_determinant g := Finset.sup_le fun p _ => by
    have e : ((clear_denominators_matrix g p.1 p.2 : ℤ) : ℝ) = product_of_denominators_entropy_decomposition_determinant g * g p.1 p.2 := by
      exact_mod_cast congrFun (congrFun (adjugate_smul_identity g) p.1) p.2
    have : (((clear_denominators_matrix g p.1 p.2).natAbs : ℕ) : ℝ) ≤ product_of_denominators_entropy_decomposition_determinant g := by
      rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg _ _)
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (matrix_max_abs_entry (clear_denominators_matrix g)) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hle)
variable (d : entropy_structure A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem inverse_matrix_bound [DecidableEq ι] (hS : A.sub_module_closure_inductive S) {g s : Matrix ι ι ℚ} (hs : s * g = 1)
    (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) :
    d.entropy_adjusted_by_matrix S g ≤ entropy_bound_m (Fintype.card ι) := by
  have hc : (product_of_denominators_entropy_decomposition_determinant g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (adjugate_entry_nonneg g).ne'
  have hu := adjugate_smul_identity g
  have hK : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 g ⊥ = ⊥ := eq_bot_iff.2 fun x hx => by
    have h := congrArg (base_tag_true A.M.W s) ((Submodule.mem_bot ℚ).1 (mem_preimage_iff_x.1 hx.2))
    rw [matrix_to_linear_map_mul_apply, hs, matrix_vec_mul_one, map_zero] at h
    exact (Submodule.mem_bot ℚ).2 h
  have hinj : Function.Injective (clear_denominators_matrix g).mulVec := fun v w hvw => by
    have h₀ : (clear_denominators_matrix g).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have h₁ : matrix_map_int_to_ring ℚ (clear_denominators_matrix g) *ᵥ (Int.cast ∘ (v - w)) = 0 := funext fun k => by
      have := RingHom.map_mulVec (Int.castRingHom ℚ) (clear_denominators_matrix g) (v - w) k
      rw [h₀, Pi.zero_apply, map_zero] at this
      exact this.symm
    rw [hu, Matrix.smul_mulVec, smul_eq_zero_iff_right hc] at h₁
    have h₂ := congrArg (s *ᵥ ·) h₁
    simp only [Matrix.mulVec_mulVec, hs, Matrix.one_mulVec, Matrix.mulVec_zero] at h₂
    funext i
    simpa [sub_eq_zero] using congrFun h₂ i
  have h_zero_locus_prop := d.g_S_bound (clear_denominators_matrix g) S hS hinj
  have hlg := finite_strict_complete_distance.rank_map_decomposition g S
  rw [hK, finite_strict_complete_distance.rank_bot_zero, add_zero] at hlg
  have nonvanishing_log_representation := mul_le_mul_of_nonneg_left (log_determinant_le_log_norm hg) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  have hrows := sparse_matrix_log_bound (clear_denominators_matrix g)
  rw [entropy_structure.entropy_adjusted_by_matrix, entropy_structure.lub_value, matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, hu, comap_smul_eq_comap hc.isUnit, hK,
    d.degree_bot_eq_zero_height_and_prime_bounds_2, map_smul_eq_map hc.isUnit, ← hlg]
  rw [matroid_structure_entropy_decomposition_determinant_3.g_S_bound, hu, map_smul_eq_map hc.isUnit] at h_zero_locus_prop
  linarith
private theorem swap_equiv_matrix_form [DecidableEq ι] :
    matrix_map_int_to_ring ℚ (left_inclusion_matrix ι ι') = fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ) := by
  ext i (j | j)
  · by_cases h : i = j
    · subst h
      simp [left_inclusion_matrix]
    · simp [left_inclusion_matrix, Matrix.one_apply, h, Ne.symm h]
  · simp [left_inclusion_matrix]
private theorem sum_elim_inl_zero (y : ι' → A.M.W) :
    base_tag_true A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι ι')) y = Sum.elim (0 : ι → A.M.W) y := by
  funext j
  rcases j with i | k
  · simp [mulVec_apply_x, right_inclusion_matrix]
  · rw [mulVec_apply_x, Finset.sum_eq_single k (fun k' _ h => by simp [right_inclusion_matrix, Ne.symm h]) (by simp)]
    simp [right_inclusion_matrix]
theorem rank_bound_identity_cols [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.sub_module_closure_inductive X) :
    d.entropy_adjusted_by_matrix X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤
      entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  have hk : matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap (left_inclusion_matrix ι ι') X = add_bounded_sub_properties ⊥ (matroid_structure_entropy_decomposition_determinant_3.flat X) := by
    ext x
    simp only [matroid_structure_entropy_decomposition_determinant_3.psi_bot_comap, matroid_structure_entropy_decomposition_determinant_3.flat, swap_equiv_matrix_form, submodule_inf_carrier, Submodule.mem_inf, mem_preimage_iff_x, mem_sub_sup,
      sub_bot_coe, Submodule.mem_bot, matrix_vec_mul_fromCols, matrix_vec_mul_one, zero_matrix_split_and_selection, add_zero, sum_elim_inl_zero]
    constructor
    · rintro ⟨hx, h₀⟩
      exact ⟨h₀, by rwa [← h₀, sum_elim_inl_inr_eq_id]⟩
    · rintro ⟨h₀, hx⟩
      rw [← h₀, sum_elim_inl_inr_eq_id] at hx
      exact ⟨hx, h₀⟩
  have h_k_g_snd := d.cut X hX
  have h₂ := log_two_lower_bound_entropy_matrix_height_bounds_3 (Fintype.card (ι ⊕ ι'))
  rw [Fintype.card_sum] at h_k_g_snd h₂
  rw [← swap_equiv_matrix_form, d.height_coe_integer_matrix hX, entropy_structure.lub_value, hk, d.sum_submodule _ _ bottom_submodule_is_good (good_closed_under_matrix_preimage _ hX),
    d.degree_bot_eq_zero_height_and_prime_bounds_2]
  have hs : matroid_structure_entropy_decomposition_determinant_3.g_S_bound (left_inclusion_matrix ι ι') X = matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero X := rfl
  rw [hs]
  push_cast at h_k_g_snd h₂
  linarith
theorem rank_swap_columns {X : A.M.Sub (ι ⊕ ι')} (hX : A.sub_module_closure_inductive X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.entropy_adjusted_by_matrix (swap X) (fromCols t' t) = d.entropy_adjusted_by_matrix X (fromCols t t') := by
  have h : (fromCols t t').submatrix (Equiv.refl κ).symm (Equiv.sumComm ι ι').symm =
      fromCols t' t := by
    ext k (j | j) <;> rfl
  rw [← h]
  exact d.index_relabeling_invariance_height_and_prime_bounds _ _ hX _
theorem rank_bound_zero_identity_cols [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.sub_module_closure_inductive X) :
    d.entropy_adjusted_by_matrix X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤
      entropy_bound_m (Fintype.card ι + Fintype.card ι') := by
  rw [← rank_swap_columns d hX, Nat.add_comm]
  exact rank_bound_identity_cols d (good_closed_under_matrix_map _ hX)

theorem rank_join_subtraction_formula [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (fromCols t t') = d.entropy_adjusted_by_matrix S' t' -
      d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (fromCols t t') ⊥)
        (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← rank_swap_columns d (good_closed_under_sum_type hS hS'), swap_prod_sub_symm, d.column_concatenation_height_formula hS' hS t' t h, ← swap_prod_sub_inf_compat,
    rank_swap_columns d (inf_col_submodule_preserves_property (good_closed_under_sum_type hS hS') _)]
private theorem rank_join_zero_cols_eq (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t' : Matrix κ ι' ℚ) :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.entropy_adjusted_by_matrix S' t' := by
  have h := d.height_block_diagonal_additive_height_and_prime_bounds hS hS' (0 : Matrix Empty ι ℚ) t'
  rw [d.height_trivial_submodule_zero hS (sub_map_zero_eq_bot S), zero_add] at h
  rw [← h]
  refine Eq.trans ?_ (d.index_relabeling_invariance_height_and_prime_bounds (Equiv.refl _) (Equiv.emptySum Empty κ) (good_closed_under_sum_type hS hS') _)
  congr 1
  · ext x
    rw [mem_reindex_iff_comp]
    rfl
theorem rank_join_zero_identity_eq_zero [DecidableEq ι'] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  rw [rank_join_zero_cols_eq d hS hS', d.height_identity_matrix_zero hS']
theorem rank_join_identity_zero_eq_zero [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← rank_swap_columns d (good_closed_under_sum_type hS hS'), swap_prod_sub_symm, rank_join_zero_cols_eq d hS' hS, d.height_identity_matrix_zero hS]
theorem rank_multiplicative_decomposition [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (p * g) ⊥ ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (g - 1) ⊥) :
    d.entropy_adjusted_by_matrix S (p * g) = d.entropy_adjusted_by_matrix S g + d.entropy_adjusted_by_matrix (S.map g : A.M.Sub ι) p := by
  have hK := inf_col_submodule_preserves_property hS (p * g)
  have := d.matrix_product_height_identity hS p g
  rwa [d.height_congruent_mod_submodule hK h, d.height_identity_matrix_zero hK, add_zero] at this
theorem rank_join_zero_cols_eq_tprime (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t' : Matrix κ ι' ℚ) :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.entropy_adjusted_by_matrix S' t' :=
  rank_join_zero_cols_eq d hS hS' t'
theorem rank_zero_rows_ignored (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℚ) :
    d.entropy_adjusted_by_matrix S (fromRows t (0 : Matrix κ' ι ℚ)) = d.entropy_adjusted_by_matrix S t := by
  have h := d.height_block_diagonal_additive_height_and_prime_bounds hS (bottom_submodule_is_good (ι := Empty)) t (0 : Matrix κ' Empty ℚ)
  rw [d.height_trivial_submodule_zero bottom_submodule_is_good (sub_map_bot_submodule_lattice_operations_3 _), add_zero] at h
  rw [← h, ← d.index_relabeling_invariance_height_and_prime_bounds (Equiv.sumEmpty ι Empty).symm (Equiv.refl _) hS]
  congr 1
  · ext x
    have h₀ : (fun k : Empty => x (.inr k)) ∈ (⊥ : A.M.Sub Empty).1 :=
      (Submodule.mem_bot ℚ).2 (funext fun k => k.elim)
    rw [mem_reindex_iff_comp, mem_sub_sup]
    exact (and_iff_left h₀).symm
  · ext (k | k) (j | j) <;> first | exact j.elim | simp
end entropy_matrix_height_bounds
end entropy_decomposition_determinant
