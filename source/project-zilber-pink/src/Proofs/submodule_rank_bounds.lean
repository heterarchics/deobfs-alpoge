module
public import Proofs.counting_function_matrix
public import Proofs.indicator_matrix_lattice
public import Proofs.step_function_lattice_metric

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_rank_step_function
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem rank_nonneg_matrix_rank_submodule (A : M.Sub ρ) : 0 ≤ theta_log_map A := ENNReal.toReal_nonneg
theorem rank_monotone_in_naturals {A B : M.Sub ρ} (h : A ≤ B) : theta_log_map A ≤ theta_log_map B := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 h

theorem rel_monotone_map_le (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    valued_lattice.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ valued_lattice.rel A B := by
  rw [← finite_strict_complete_distance.rel_toReal_eq_rel, ← finite_strict_complete_distance.rel_toReal_eq_rel]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) (M.rel_monotone_map_le t A B)

theorem rank_submatrix_monotonicity (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    theta_log_map (M := M) (A.map t) - theta_log_map (M := M) (B.map t) ≤ theta_log_map A - theta_log_map B := by
  have e := rel_monotone_map_le (M := M) t A B
  simp only [valued_lattice.rel, finite_strict_complete_distance.val_unfold, inf_eq_right.2 h, inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t h)] at e
  exact e

theorem rank_map_leq (t : Matrix ρ' ρ K) (A : M.Sub ρ) : theta_log_map (M := M) (A.map t) ≤ theta_log_map A := finite_strict_complete_distance.rank_map_leq t A

theorem rank_map_eq_of_split [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    theta_log_map (M := M) (A.map t) = theta_log_map A := by
  rw [finite_strict_complete_distance.rank_map_decomposition t A, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_bot_preimage_eq_bot h, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, add_zero]

section
omit [Fintype κ] [Fintype κ']
theorem column_rank_leq_total (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    vec_single_of_vanishing (fun j => (v j i : K)) (U i) ≤ weighted_sup_of_submodules v U :=
  le_iSup (fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => (v j i : K)) (U i)) i

theorem total_rank_le_of_columns {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, vec_single_of_vanishing (fun j => (v j i : K)) (U i) ≤ S) : weighted_sup_of_submodules v U ≤ S := iSup_le h

theorem rank_monotone_in_submodules (v : Matrix ρ κ ℤ) : Monotone (weighted_sup_of_submodules (M := M) v) := fun _ _ h =>
  total_rank_le_of_columns fun i => (matroid_structure_entropy_decomposition_determinant_4.Sub.image_monotone_subset _ (h i)).trans (column_rank_leq_total v _ i)

theorem total_rank_bot (v : Matrix ρ κ ℤ) : weighted_sup_of_submodules (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (total_rank_le_of_columns fun _ => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 _).le)

theorem rank_eq_top_of_unit_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : weighted_sup_of_submodules v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun x _ => ?_) (iSup_le fun j => column_rank_leq_total v U (f j)))
  rw [finite_strict_complete_distance.carrier_sup_eq_iSup_carrier]
  have e : x = ∑ j, fun j' => ((v j' (f j) : ℤ) : K) • x j := by
    funext j'
    simp [Finset.sum_apply, hf]
  rw [e]
  exact Submodule.sum_mem_iSup fun j => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2 ⟨x j, by rw [(hf j).1]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _, rfl⟩

theorem rank_full_implies_surjective [DecidableEq ρ] {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v) : weighted_sup_of_submodules (M := M) v ⊤ = ⊤ :=
  rank_eq_top_of_unit_columns fun j => (boolean_component_weight j).imp fun _ hi => ⟨rfl, hi⟩

theorem rank_map_mul_matrix (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (weighted_sup_of_submodules v U).map (matrix_map_int_to_ring K p) = weighted_sup_of_submodules (p * v) U := by
  simp only [weighted_sup_of_submodules, finite_strict_complete_distance.map_sup_commutes, matroid_structure_entropy_decomposition_determinant_4.Sub.map_pow_commute_mul_vec]
  congr 1
  funext i
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem rank_from_cols_decompose (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    weighted_sup_of_submodules (Matrix.fromCols v v') U = weighted_sup_of_submodules v (fun i => U (.inl i)) ⊔ weighted_sup_of_submodules v' fun i => U (.inr i) := by
  simp only [weighted_sup_of_submodules, iSup_sum, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

theorem zero_matrix_map_eq_bot (U : κ → M.Sub Unit) : weighted_sup_of_submodules (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 <| total_rank_le_of_columns fun i => by
    show (U i).map _ ≤ ⊥
    convert (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot (U i)).le using 2
    ext
    simp

theorem scalar_mul_invariant {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : vec_single_of_vanishing (fun j => q * w j) U = vec_single_of_vanishing w U := by
  have e : (Matrix.of fun j (_ : Unit) => q * w j) = q • Matrix.of fun j (_ : Unit) => w j := by ext; simp
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing]
  rw [e, matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (IsUnit.mk0 q hq)]
end

private theorem matrix_map_as_submodule_map (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    weighted_sup_of_submodules v U = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
  finite_strict_complete_distance.sup_diagonal_map_eq_map_pi (matrix_map_int_to_ring K v) U

theorem rel_bound_matrix_map (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    valued_lattice.rel (weighted_sup_of_submodules v U) (weighted_sup_of_submodules v V) ≤ ∑ i, valued_lattice.rel (U i) (V i) := by
  rw [matrix_map_as_submodule_map, matrix_map_as_submodule_map]
  refine (rel_monotone_map_le _ _ _).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal_eq_rel, M.rel_pi_eq_sum_submodule_relation_properties, ENNReal.toReal_sum fun _ _ => finite_strict_complete_distance.rel_C_L_finite _ _]
  exact (Finset.sum_congr rfl fun i _ => finite_strict_complete_distance.rel_toReal_eq_rel _ _).le

theorem norm_diff_bound_by_rel_sum (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    theta_log_map (weighted_sup_of_submodules v U) - theta_log_map (weighted_sup_of_submodules v V) ≤ ∑ i, valued_lattice.rel (U i) (V i) := by
  have e := rel_bound_matrix_map v U V
  simp only [valued_lattice.rel, finite_strict_complete_distance.val_unfold] at e ⊢
  linarith [rank_monotone_in_naturals (M := M) (inf_le_right : weighted_sup_of_submodules v U ⊓ weighted_sup_of_submodules v V ≤ weighted_sup_of_submodules v V)]

theorem norm_diff_bound_by_size_diff (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    theta_log_map (weighted_sup_of_submodules v U) - theta_log_map (weighted_sup_of_submodules v V) ≤ ∑ i, (theta_log_map (U i) - theta_log_map (V i)) :=
  (norm_diff_bound_by_rel_sum v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [valued_lattice.rel, inf_eq_right.2 (h i)]; rfl

theorem identity_matrix_map_norm_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    theta_log_map (weighted_sup_of_submodules (1 : Matrix ρ ρ ℤ) U) = ∑ j, theta_log_map (U j) := by
  rw [matrix_map_as_submodule_map, rank_map_eq_of_split (s := Matrix.of fun (p : Unit × ρ) k => ((1 : Matrix ρ ρ ℤ) k p.2 : K)),
    finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem matrix_product_map_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : weighted_sup_of_submodules (v * q) U' ≤ weighted_sup_of_submodules v U :=
  total_rank_le_of_columns fun i' => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun x hx => by
    obtain ⟨y, hy, hxy⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (weighted_sup_of_submodules v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · convert (weighted_sup_of_submodules v U).1.zero_mem using 1; funext j; simp [hq]
    · exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 (column_rank_leq_total v U i) _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2
        ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 (h i i' hq) _ ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem from_rows_norm_eq (V : κ → M.Sub Unit) :
    theta_log_map (weighted_sup_of_submodules (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = theta_log_map (weighted_sup_of_submodules v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e, ← rank_map_mul_matrix, rank_map_eq_of_split (s := matrix_map_int_to_ring K (Matrix.fromCols (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ ρ' ℤ)))]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem block_matrix_norm_lower_bound : theta_log_map (weighted_sup_of_submodules v fun i => U (.inl i)) + theta_log_map (weighted_sup_of_submodules v' fun i => U (.inr i)) ≤
    theta_log_map (weighted_sup_of_submodules (Matrix.fromBlocks v w 0 v') U) := by
  set X := weighted_sup_of_submodules (Matrix.fromBlocks v w 0 v') U
  let P : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have hP : P * Matrix.fromBlocks v w 0 v' = Matrix.fromCols 0 v' := by
    ext i (j | j) <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP0 : P * Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = 0 := by
    ext i j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
  have is_unit_preserved_under_ring_map : X.map (matrix_map_int_to_ring K P) = weighted_sup_of_submodules v' fun i => U (.inr i) := by
    rw [rank_map_mul_matrix, hP, rank_from_cols_decompose, zero_matrix_map_eq_bot, bot_sup_eq]
  have existence_of_differentiable_determinant_function : weighted_sup_of_submodules (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring K P) ⊥ := by
    refine le_inf (total_rank_le_of_columns fun i => ?_) (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (by rw [rank_map_mul_matrix, hP0, zero_matrix_map_eq_bot]))
    have e : (fun j => ((Matrix.fromRows v (0 : Matrix ρ' κ ℤ) j i : ℤ) : K)) =
        fun j => ((Matrix.fromBlocks v w 0 v' j (.inl i) : ℤ) : K) := by
      funext j; cases j <;> simp
    rw [e]; exact column_rank_leq_total _ U (.inl i)
  have := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring K P) X
  rw [is_unit_preserved_under_ring_map] at this
  linarith [rank_monotone_in_naturals existence_of_differentiable_determinant_function, from_rows_norm_eq (ρ' := ρ') v fun i => U (.inl i)]

theorem block_diag_matrix_norm_eq : theta_log_map (weighted_sup_of_submodules (Matrix.fromBlocks v 0 0 v') U) =
    theta_log_map (weighted_sup_of_submodules v fun i => U (.inl i)) + theta_log_map (weighted_sup_of_submodules v' fun i => U (.inr i)) := by
  refine le_antisymm ((rank_monotone_in_naturals (total_rank_le_of_columns ?_)).trans (finite_strict_complete_distance.rank_direct_sum_additive _ _).le) (block_matrix_norm_lower_bound v 0 v' U)
  intro i
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.2 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.1 hx
  subst hxy
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 (column_rank_leq_total v _ i) _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2 ⟨y, hy, by funext j; simp⟩)
  · convert (weighted_sup_of_submodules v fun i => U (.inl i)).1.zero_mem using 1; funext j; simp
  · convert (weighted_sup_of_submodules v' fun i => U (.inr i)).1.zero_mem using 1; funext j; simp
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 (column_rank_leq_total v' _ i) _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end entropy_decomposition_determinant.matrix_rank_step_function
