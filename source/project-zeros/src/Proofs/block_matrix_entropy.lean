module

public import Proofs.truncated_matrix_construction
public import Proofs.matrix_truncation_filtration
public import Proofs.submodule_coloring_predicate

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace labeled_edge_structure

namespace block_matrix_and_submodule_decomposition

theorem alternating_binomial_rational_bound (pair_relation_def j o : ℕ) (hj : j < 2 * pair_relation_def) (ho : o < 2 * pair_relation_def) (u : ℤ) (hu : u ≠ 0) :
    |(((-1 : ℚ) ^ o * (((2 * pair_relation_def - j + o - 1).choose o : ℕ) : ℚ) *
        (u : ℚ) ^ (-((2 * pair_relation_def - j + o : ℕ) : ℤ)) : ℚ) : ℝ)| ≤ 4 ^ (2 * pair_relation_def) := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hz : |(u : ℝ)| ^ (-((2 * pair_relation_def - j + o : ℕ) : ℤ)) ≤ 1 := by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hc : (((2 * pair_relation_def - j + o - 1).choose o : ℕ) : ℝ) ≤ 4 ^ (2 * pair_relation_def) := by
    have h : (2 * pair_relation_def - j + o - 1).choose o ≤ 4 ^ (2 * pair_relation_def) :=
      calc (2 * pair_relation_def - j + o - 1).choose o ≤ 2 ^ (2 * pair_relation_def - j + o - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (2 * pair_relation_def)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (2 * pair_relation_def) := by rw [pow_mul]; norm_num
    exact_mod_cast h
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
    Rat.cast_intCast]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_zpow]
  calc (((2 * pair_relation_def - j + o - 1).choose o : ℕ) : ℝ) * |(u : ℝ)| ^ (-((2 * pair_relation_def - j + o : ℕ) : ℤ))
      ≤ (((2 * pair_relation_def - j + o - 1).choose o : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
    _ ≤ 4 ^ (2 * pair_relation_def) := by rw [mul_one]; exact hc

theorem clog_bound_by_log (N : ℕ) (hN : 1 ≤ N) : ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 4 * Real.log (2 * N) := by
  have linear_le_tower := Real.log_two_gt_d9
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_mem_cast : 0 ≤ Real.log N := Real.log_nonneg hN'
  rw [Real.log_mul (by norm_num) (by positivity)]
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    simp
    linarith
  · have hc := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
    rw [Nat.pred_eq_sub_one] at hc
    have nonvanishing_log_representation : (((Nat.clog 2 N - 1 : ℕ) : ℝ)) * Real.log 2 < Real.log N := by
      have h2 : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < N := by exact_mod_cast hc
      have h3 := Real.log_lt_log (by positivity) h2
      rwa [Real.log_pow] at h3
    have hcle : ((Nat.clog 2 N : ℕ) : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 N ≤ (Nat.clog 2 N - 1) + 1 := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt linear_le_tower) hp]

theorem entropy_bound_log_upper (N : ℕ) (hN : 1 ≤ N) : entropy_bound_m (N + N) ≤ 4 * N * Real.log (2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold entropy_bound_m
  push_cast
  have h2 : Real.log (2 * ((N : ℝ) + N)) = Real.log 2 + Real.log (2 * N) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h3 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ N)]

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def block_matrix_construction_block_matrix_and_submodule_decomposition (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.pair_relation_def)) × Unit) (Fin (2 * F.pair_relation_def) × Fin k) ℚ :=
  Matrix.of fun p alg_hom_rename => F.matrix_row_entry a c p.1 alg_hom_rename

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem block_matrix_truncation (a : ℕ) (c : Fin k) (n : ℕ) (x : Fin (2 * F.pair_relation_def) × Fin k → W)
    (m : Fin (k * (2 * F.pair_relation_def))) :
    base_tag_true W (F.matrix_row_truncated a c n) x m = if (m : ℕ) < n then base_tag_true W (F.matrix_row_entry a c) x m else 0 := by
  rw [mulVec_apply_x]
  split_ifs with h
  · rw [mulVec_apply_x]; simp [matrix_row_truncated, h]
  · simp [matrix_row_truncated, h]

theorem block_matrix_eval (a : ℕ) (c : Fin k) (x : Fin (2 * F.pair_relation_def) × Fin k → W)
    (p : Fin (k * (2 * F.pair_relation_def)) × Unit) : base_tag_true W (block_matrix_construction_block_matrix_and_submodule_decomposition F a c) x p = base_tag_true W (F.matrix_row_entry a c) x p.1 := by
  simp [mulVec_apply_x, block_matrix_construction_block_matrix_and_submodule_decomposition]

theorem matrix_mul_diag_index_eq (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def))) (x : Fin (2 * F.pair_relation_def) × Fin k → W)
    (u : Unit) : base_tag_true W (F.matrix_single_row a c n) x u = base_tag_true W (F.matrix_row_entry a c) x n := by
  simp [mulVec_apply_x, matrix_single_row]

theorem diag_matrix_mul_vec_eq_trunc {m : ℕ} (n : ℕ) (y : Fin m × Unit → W) (p : Fin m × Unit) :
    base_tag_true W (Matrix.of fun p q : Fin m × Unit => if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) y p =
      if (p.1 : ℕ) < n then y p else 0 := by
  rw [mulVec_apply_x]
  split_ifs with h <;> simp [h]

theorem sub_module_map_diag_decomp (a : ℕ) (c : Fin k) (n : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_row_truncated a c n) (⊥ : A.M.Sub (Fin (k * (2 * F.pair_relation_def)))) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (block_matrix_construction_block_matrix_and_submodule_decomposition F a c) (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun p q : Fin (k * (2 * F.pair_relation_def)) × Unit =>
        if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) ⊥) := by
  ext x
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, funext_iff, Pi.zero_apply,
    block_matrix_truncation, diag_matrix_mul_vec_eq_trunc, block_matrix_eval]
  constructor
  · intro h p
    exact h p.1
  · intro h m
    exact h (m, ())

theorem sub_module_succ_decompose (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def))) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_row_truncated a c ((n : ℕ) + 1)) (⊥ : A.M.Sub (Fin (k * (2 * F.pair_relation_def)))) =
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_row_truncated a c n) ⊥ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_single_row a c n) (⊥ : A.M.Sub Unit) := by
  ext x
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot,
    funext_iff, Pi.zero_apply, block_matrix_truncation, matrix_mul_diag_index_eq, forall_const]
  constructor
  · intro h
    refine ⟨fun m => ?_, ?_⟩
    · have hm := h m
      by_cases h1 : (m : ℕ) < n
      · rw [if_pos (by omega)] at hm
        rw [if_pos h1]
        exact hm
      · rw [if_neg h1]
    · have hm := h n
      rwa [if_pos (by omega)] at hm
  · rintro ⟨h, hn⟩ m
    by_cases h1 : (m : ℕ) < n + 1
    · rw [if_pos h1]
      by_cases h2 : (m : ℕ) < n
      · have hm := h m
        rwa [if_pos h2] at hm
      · have hmn : m = n := Fin.ext (by omega)
        rw [hmn]
        exact hn
    · rw [if_neg h1]

theorem matrix_at_zero_is_zero (a : ℕ) (c : Fin k) : F.matrix_row_truncated a c 0 = 0 := by
  ext m alg_hom_rename
  simp [matrix_row_truncated]

theorem submodule_at_zero_is_top (a : ℕ) (c : Fin k) : F.submodule_from_truncated_matrix a c 0 = F.S := by
  simp [submodule_from_truncated_matrix, matrix_at_zero_is_zero, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]

theorem submodule_succ_meet (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def))) :
    F.submodule_from_truncated_matrix a c ((n : ℕ) + 1) = F.submodule_from_truncated_matrix a c n ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_single_row a c n) (⊥ : A.M.Sub Unit) := by
  simp only [submodule_from_truncated_matrix]
  rw [sub_module_succ_decompose, inf_assoc]

theorem submodule_map_commutes_block_matrix_and_submodule_decomposition (a : ℕ) (c : Fin k) (n : ℕ) :
    (F.submodule_from_truncated_matrix a c n).map (block_matrix_construction_block_matrix_and_submodule_decomposition F a c) = truncated_submodule (F.S.map (block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) n := by
  unfold truncated_submodule
  simp only [submodule_from_truncated_matrix]
  rw [sub_module_map_diag_decomp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq]

theorem submodule_map_full_is_bot (a : ℕ) (c : Fin k) :
    ((F.submodule_from_truncated_matrix a c (k * (2 * F.pair_relation_def))).map (block_matrix_construction_block_matrix_and_submodule_decomposition F a c) : A.M.Sub (Fin (k * (2 * F.pair_relation_def)) × Unit)) = ⊥ := by
  rw [submodule_map_commutes_block_matrix_and_submodule_decomposition]
  unfold truncated_submodule
  have h : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun p q : Fin (k * (2 * F.pair_relation_def)) × Unit =>
      if p = q ∧ (p.1 : ℕ) < k * (2 * F.pair_relation_def) then (1 : ℚ) else 0)
        (⊥ : A.M.Sub (Fin (k * (2 * F.pair_relation_def)) × Unit)) = ⊥ := by
    ext y
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, funext_iff, Pi.zero_apply, diag_matrix_mul_vec_eq_trunc]
    simp
  rw [h, inf_bot_eq]

theorem unit_matrix_mul_eq_indexed_matrix (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def))) :
    single_column_matrix (κ := Unit) n * block_matrix_construction_block_matrix_and_submodule_decomposition F a c = F.matrix_single_row a c n := by
  ext u alg_hom_rename
  simp [single_column_matrix, block_matrix_construction_block_matrix_and_submodule_decomposition, matrix_single_row, Matrix.mul_apply]

theorem surjectivity_transfer (a : ℕ) (c : Fin k) (h : matrix_bounded_by_entropy_decomposition_determinant (F.matrix_row_entry a c) (4 ^ (2 * F.pair_relation_def))) :
    matrix_bounded_by_entropy_decomposition_determinant (block_matrix_construction_block_matrix_and_submodule_decomposition F a c) (4 ^ (2 * F.pair_relation_def)) := fun p alg_hom_rename => by
  simpa [block_matrix_construction_block_matrix_and_submodule_decomposition] using h p.1 alg_hom_rename

theorem full_submodule_property : A.sub_module_closure_inductive F.S := by
  unfold S reverse_window_sequence
  exact sub_preserves fun v => fintype_submodule_property fun i => (F.E.fin v).2 _

end block_matrix_and_submodule_decomposition

theorem surjectivity_from_nonzero_entries {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k) {a : ℕ} (ha : 1 ≤ a)
    (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) : matrix_bounded_by_entropy_decomposition_determinant (F.matrix_row_entry a c) (4 ^ (2 * F.pair_relation_def)) := by
  intro n alg_hom_rename
  have hn : (n : ℕ) / k < 2 * F.pair_relation_def :=
    (Nat.div_lt_iff_lt_mul (by have := F.two_le; omega)).2 (lt_of_lt_of_eq n.2 (Nat.mul_comm _ _))
  have h := block_matrix_and_submodule_decomposition.alternating_binomial_rational_bound F.pair_relation_def alg_hom_rename.1 ((n : ℕ) / k) alg_hom_rename.1.2 hn _ (hu (F.fin_cyclic_shift c n) alg_hom_rename.2)
  exact h

theorem degree_sum_bound_step_function_and_node_energy : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (F : labeled_edge_structure A k) (a : ℕ),
    1 ≤ a → (∀ w v, F.u a w v ≠ 0) → ∀ c : Fin k,
      d.deg F.S - ∑ n : Fin (k * (2 * F.pair_relation_def)), d.deg ((F.submodule_from_truncated_matrix a c n).map (F.matrix_single_row a c n) : A.M.Sub Unit) +
          ∑ n : Fin (k * (2 * F.pair_relation_def)), tor d (F.submodule_from_truncated_matrix a c n) (F.matrix_single_row a c n) ≤
        k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log 4 +
          C * (k * (2 * F.pair_relation_def) : ℕ) * Real.log (2 * (k * (2 * F.pair_relation_def) : ℕ)) := by
  obtain ⟨C0, valuation_compat_3⟩ := entropy_uniform_constant_bound
  refine ⟨8 + 4 * max C0 0, ?_⟩
  intro A d k F a ha hu c
  have hS := block_matrix_and_submodule_decomposition.full_submodule_property F
  have hSn : ∀ n : ℕ, A.sub_module_closure_inductive (F.submodule_from_truncated_matrix a c n) := fun n => good_closed_under_meet hS (good_closed_under_matrix_preimage _ bottom_submodule_is_good)
  have hper : ∀ n : Fin (k * (2 * F.pair_relation_def)), tor d (F.submodule_from_truncated_matrix a c n) (F.matrix_single_row a c n) =
      (d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c n) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) -
          d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c ((n : ℕ) + 1)) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) +
        d.entropy_adjusted_by_matrix (truncated_submodule (F.S.map (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) n) (single_column_matrix (κ := Unit) n) +
        (d.deg (F.submodule_from_truncated_matrix a c ((n : ℕ) + 1)) - d.deg (F.submodule_from_truncated_matrix a c n)) +
        d.deg ((F.submodule_from_truncated_matrix a c n).map (F.matrix_single_row a c n) : A.M.Sub Unit) := by
    intro n
    have hmul := d.matrix_product_height_identity (hSn n) (single_column_matrix (κ := Unit) n) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)
    rw [block_matrix_and_submodule_decomposition.unit_matrix_mul_eq_indexed_matrix, ← block_matrix_and_submodule_decomposition.submodule_succ_meet, block_matrix_and_submodule_decomposition.submodule_map_commutes_block_matrix_and_submodule_decomposition] at hmul
    simp only [tor]
    rw [← block_matrix_and_submodule_decomposition.submodule_succ_meet]
    linarith
  rw [Finset.sum_congr rfl fun n _ => hper n]
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ n : Fin (k * (2 * F.pair_relation_def)), (d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c n) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) -
      d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c ((n : ℕ) + 1)) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) =
      d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c 0) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) -
        d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c (k * (2 * F.pair_relation_def))) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c m) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) -
      d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c (m + 1)) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) _).trans
      (Finset.sum_range_sub' (fun m => d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c m) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) _)
  have e2 : ∑ n : Fin (k * (2 * F.pair_relation_def)), (d.deg (F.submodule_from_truncated_matrix a c ((n : ℕ) + 1)) - d.deg (F.submodule_from_truncated_matrix a c n)) =
      d.deg (F.submodule_from_truncated_matrix a c (k * (2 * F.pair_relation_def))) - d.deg (F.submodule_from_truncated_matrix a c 0) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.deg (F.submodule_from_truncated_matrix a c (m + 1)) - d.deg (F.submodule_from_truncated_matrix a c m)) _).trans
      (Finset.sum_range_sub (fun m => d.deg (F.submodule_from_truncated_matrix a c m)) _)
  have eval_rename_sum_inr_eq_aeval_map : ∑ n : Fin (k * (2 * F.pair_relation_def)), d.entropy_adjusted_by_matrix (truncated_submodule (F.S.map (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) n)
      (single_column_matrix (κ := Unit) n) = column_weight_sum d (F.S.map (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) := rfl
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, block_matrix_and_submodule_decomposition.submodule_at_zero_is_top]
  have h0 : d.entropy_adjusted_by_matrix (F.submodule_from_truncated_matrix a c (k * (2 * F.pair_relation_def))) (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) = 0 :=
    d.height_trivial_submodule_zero (hSn _) (block_matrix_and_submodule_decomposition.submodule_map_full_is_bot F a c)
  have hlast : d.deg (F.submodule_from_truncated_matrix a c (k * (2 * F.pair_relation_def))) ≤ 0 := d.nonpos _ (hSn _)
  have hnorm := block_matrix_and_submodule_decomposition.surjectivity_transfer F a c (surjectivity_from_nonzero_entries F ha hu c)
  have hV := d.height_upper_bound_height_and_prime_bounds hS (by positivity : (0 : ℝ) < 4 ^ (2 * F.pair_relation_def)) hnorm
  have hcard : Fintype.card (Fin (2 * F.pair_relation_def) × Fin k) + Fintype.card (Fin (k * (2 * F.pair_relation_def)) × Unit) =
      k * (2 * F.pair_relation_def) + k * (2 * F.pair_relation_def) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    ring
  rw [hcard] at hV
  have hlg : finite_strict_complete_distance.is_pow_of_succ (M := A.M) (F.S.map (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) :
      A.M.Sub (Fin (k * (2 * F.pair_relation_def)) × Unit)) ≤ ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) := by
    calc finite_strict_complete_distance.is_pow_of_succ (M := A.M) (F.S.map (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) : A.M.Sub (Fin (k * (2 * F.pair_relation_def)) × Unit))
        ≤ finite_strict_complete_distance.is_pow_of_succ (M := A.M) (⊤ : A.M.Sub (Fin (k * (2 * F.pair_relation_def)) × Unit)) :=
          finite_strict_complete_distance.val_strictMono_x.monotone le_top
      _ = ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) := by
          rw [finite_strict_complete_distance.rank_top_formula, A.mass]
          simp
  have h_log_four : 0 ≤ Real.log ((4 : ℝ) ^ (2 * F.pair_relation_def)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hV' : d.entropy_adjusted_by_matrix F.S (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c) ≤
      k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log 4 + 2 * entropy_bound_m (k * (2 * F.pair_relation_def) + k * (2 * F.pair_relation_def)) := by
    have h1 := mul_le_mul_of_nonneg_right hlg h_log_four
    have h2 : ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) * Real.log ((4 : ℝ) ^ (2 * F.pair_relation_def)) =
        k * (2 * F.pair_relation_def : ℕ) ^ 2 * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hΦ := valuation_compat_3 A d Unit (k * (2 * F.pair_relation_def)) (F.S.map (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) (good_closed_under_matrix_map _ hS)
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hΦ
  have hN1 : 1 ≤ k * (2 * F.pair_relation_def) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.h_pair_relation_def; omega)
  have term_cyqaoq : (0 : ℝ) ≤ ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) := Nat.cast_nonneg _
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := block_matrix_and_submodule_decomposition.clog_bound_by_log (k * (2 * F.pair_relation_def)) hN1
  have filter_eval_clear_denominator := block_matrix_and_submodule_decomposition.entropy_bound_log_upper (k * (2 * F.pair_relation_def)) hN1
  have h_sigma_on_closure : (0 : ℝ) ≤ ((Nat.clog 2 (k * (2 * F.pair_relation_def)) : ℕ) : ℝ) + 1 := by positivity
  have diagonalize_cover_result : column_weight_sum d (F.S.map (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c)) ≤
      max C0 0 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ))) := by
    calc column_weight_sum d (F.S.map (block_matrix_and_submodule_decomposition.block_matrix_construction_block_matrix_and_submodule_decomposition F a c))
        ≤ C0 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.pair_relation_def)) : ℕ) : ℝ) + 1) := hΦ
      _ ≤ max C0 0 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.pair_relation_def)) : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) term_cyqaoq) h_sigma_on_closure
      _ ≤ _ := mul_le_mul_of_nonneg_left nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (mul_nonneg (le_max_right _ _) term_cyqaoq)
  have hfin : (8 + 4 * max C0 0) * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) *
      Real.log (2 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ)) =
      2 * (4 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) * Real.log (2 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ))) +
        max C0 0 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ))) := by
    ring
  rw [hfin]
  linarith

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
