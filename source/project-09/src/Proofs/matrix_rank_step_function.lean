module

public import Proofs.counting_function_gaussian
public import Proofs.indicator_matrix_submodule
public import Proofs.modular_lattice_step_metric

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_rank_step_function
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem rank_nonneg_matrix_rank_submodule (A : M.Sub ρ) : 0 ≤ log_cubed_bound A := valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_2 A
theorem rank_mono_x {A B : M.Sub ρ} (h : A ≤ B) : log_cubed_bound A ≤ log_cubed_bound B := val_strictMono_2.monotone h

theorem rank_diff_map_le (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    log_cubed_bound (M := M) (A.map t) - log_cubed_bound (M := M) (B.map t) ≤ log_cubed_bound A - log_cubed_bound B := by
  have := rank_mono_x (inf_le_inf_right (reindex_T t ⊥) h)
  linarith [entropy_map_add_comap t A, entropy_map_add_comap t B]

theorem rank_le_of_map (t : Matrix ρ' ρ K) (A : M.Sub ρ) : log_cubed_bound (M := M) (A.map t) ≤ log_cubed_bound A := by
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3, val_bot_eq_zero_matroid_filtration_valuation, sub_zero] using rank_diff_map_le t (bot_le : ⊥ ≤ A)

theorem rank_eq_of_map_split [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    log_cubed_bound (M := M) (A.map t) = log_cubed_bound A := by
  rw [entropy_map_add_comap t A, sub_comap_bot_eq_bot h, inf_bot_eq, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

theorem rel_le_of_monotone_val_preserving (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    valued_lattice.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ valued_lattice.rel A B :=
  (sub_le_sub_left (rank_mono_x (sub_map_inf_le t A B)) _).trans (rank_diff_map_le t inf_le_left)

section
omit [Fintype κ] [Fintype κ']
theorem column_rank_le_total_rank (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    Sub_scaled (fun j => (v j i : K)) (U i) ≤ weighted_sup_of_submodules v U := le_iSup (fun i => Sub_scaled (fun j => (v j i : K)) (U i)) i

theorem total_rank_le_of_columns {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, Sub_scaled (fun j => (v j i : K)) (U i) ≤ S) : weighted_sup_of_submodules v U ≤ S := iSup_le h

theorem total_rank_monotone (v : Matrix ρ κ ℤ) : Monotone (weighted_sup_of_submodules (M := M) v) :=
  fun _ _ h => iSup_mono fun i => valuation_mono_sub _ (h i)

theorem total_rank_bot (v : Matrix ρ κ ℤ) : weighted_sup_of_submodules (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (total_rank_le_of_columns fun _ => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3 _).le)

theorem total_rank_eq_top_of_standard_basis [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : weighted_sup_of_submodules v U = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨i, hU, boolean_component_weight⟩ := h j
  refine column_rank_le_total_rank v U i (mem_vector_image_iff.2 ⟨x j, hU ▸ top_sub_contains_all _, funext fun j' => ?_⟩)
  by_cases e : j' = j <;> simp [boolean_component_weight, e]

theorem total_rank_top_of_full_rank [DecidableEq ρ] {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v) : weighted_sup_of_submodules (M := M) v ⊤ = ⊤ :=
  total_rank_eq_top_of_standard_basis fun j => (boolean_component_weight j).imp fun _ h => ⟨rfl, h⟩

theorem total_rank_map_mul (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (weighted_sup_of_submodules v U).map (matrix_map_int_to_ring K p) = weighted_sup_of_submodules (p * v) U := by
  refine ((map_comap_galois_connection (matrix_map_int_to_ring K p)).l_iSup (f := fun i => Sub_scaled (fun j => (v j i : K)) (U i))).trans
    (iSup_congr fun i => ?_)
  rw [sub_map_mul_vec]
  congr 1
  funext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem total_rank_fromCols (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    weighted_sup_of_submodules (Matrix.fromCols v v') U = weighted_sup_of_submodules v (fun i => U (.inl i)) ⊔ weighted_sup_of_submodules v' fun i => U (.inr i) :=
  iSup_sum

theorem total_rank_zero (U : κ → M.Sub Unit) : weighted_sup_of_submodules (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 (total_rank_le_of_columns fun i => by
    rintro x hx
    obtain ⟨w, -, rfl⟩ := mem_vector_image_iff.1 hx
    exact mem_submodule_bot_iff.2 (by funext j; simp))

theorem column_rank_scalar_mul {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : Sub_scaled (fun j => q * w j) U = Sub_scaled w U :=
  submodule_map_smul_matrix_eq hq.isUnit (Matrix.of fun j (_ : Unit) => w j) U
end

theorem total_rank_rel_le_sum_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    valued_lattice.rel (weighted_sup_of_submodules v U) (weighted_sup_of_submodules v V) ≤ ∑ i, valued_lattice.rel (U i) (V i) := by
  rw [weighted_sup_of_submodules, ← Finset.sup_univ_eq_iSup]
  exact (valued_lattice.rel_sup_le_sum_modular_lattice_metric_2 _ _ _).trans (Finset.sum_le_sum fun i _ =>
    (valued_lattice.rel_antimono_right _ (column_rank_le_total_rank v V i)).trans (rel_le_of_monotone_val_preserving _ _ _))

theorem total_rank_diff_le_sum_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    log_cubed_bound (weighted_sup_of_submodules v U) - log_cubed_bound (weighted_sup_of_submodules v V) ≤ ∑ i, valued_lattice.rel (U i) (V i) :=
  (sub_le_sub_left (rank_mono_x inf_le_right) _).trans (total_rank_rel_le_sum_rel v U V)

theorem matrix_weight_monotone_subtraction (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    log_cubed_bound (weighted_sup_of_submodules v U) - log_cubed_bound (weighted_sup_of_submodules v V) ≤ ∑ i, (log_cubed_bound (U i) - log_cubed_bound (V i)) := by
  refine (total_rank_diff_le_sum_rel v U V).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [valued_lattice.rel, inf_eq_right.2 (h i)]
  rfl

theorem identity_matrix_weight_sum [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    log_cubed_bound (weighted_sup_of_submodules (1 : Matrix ρ ρ ℤ) U) = ∑ j, log_cubed_bound (U j) := by
  have up := matrix_weight_monotone_subtraction (1 : Matrix ρ ρ ℤ) U ⊥ bot_le
  have low := matrix_weight_monotone_subtraction (1 : Matrix ρ ρ ℤ) ⊤ U le_top
  rw [total_rank_top_of_full_rank fun j => ⟨j, fun j' => Matrix.one_apply⟩, val_top_formula] at low
  simp only [total_rank_bot, Pi.bot_apply, val_bot_eq_zero_matroid_filtration_valuation, sub_zero] at up
  simp only [Pi.top_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  rw [finite_strict_complete_distance.top_val] at low
  linarith

omit [Fintype κ'] in
theorem matrix_product_weight_bound (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : weighted_sup_of_submodules (v * q) U' ≤ weighted_sup_of_submodules v U := by
  refine total_rank_le_of_columns fun i' x hx => ?_
  obtain ⟨w, hw, rfl⟩ := mem_vector_image_iff.1 hx
  have e : (fun j => (((v * q) j i' : ℤ) : K) • w) = ∑ i, (q i i' : K) • fun j => (v j i : K) • w := by
    funext j
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (q i i') 0 with h₀ | h₀
  · simp [h₀]
  · exact Submodule.smul_mem _ _ (column_rank_le_total_rank v U i (mem_vector_image_iff.2 ⟨w, h i i' h₀ hw, rfl⟩))

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem from_rows_weight_invariance (V : κ → M.Sub Unit) :
    log_cubed_bound (weighted_sup_of_submodules (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = log_cubed_bound (weighted_sup_of_submodules v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  rw [e, ← total_rank_map_mul]
  refine rank_eq_of_map_split (s := Matrix.fromCols 1 0) ?_ _
  ext j j'
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem block_matrix_weight_lower_bound : log_cubed_bound (weighted_sup_of_submodules v fun i => U (.inl i)) + log_cubed_bound (weighted_sup_of_submodules v' fun i => U (.inr i)) ≤
    log_cubed_bound (weighted_sup_of_submodules (Matrix.fromBlocks v w 0 v') U) := by
  let p : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have image : (weighted_sup_of_submodules (Matrix.fromBlocks v w 0 v') U).map (matrix_map_int_to_ring K p) = weighted_sup_of_submodules v' fun i => U (.inr i) := by
    rw [total_rank_map_mul, Matrix.fromCols_mul_fromBlocks, total_rank_fromCols]
    simp [total_rank_zero]
  have ker : weighted_sup_of_submodules (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      weighted_sup_of_submodules (Matrix.fromBlocks v w 0 v') U ⊓ reindex_T (matrix_map_int_to_ring K p) ⊥ := by
    refine le_inf ?_ (sub_map_le_iff_le_comap.1 ?_)
    · rw [← Matrix.fromCols_fromRows_eq_fromBlocks, total_rank_fromCols]
      exact le_sup_left
    · rw [total_rank_map_mul, Matrix.fromCols_mul_fromRows]
      simp [total_rank_zero]
  rw [entropy_map_add_comap (matrix_map_int_to_ring K p) (weighted_sup_of_submodules (Matrix.fromBlocks v w 0 v') U), image, add_comm,
    ← from_rows_weight_invariance (ρ' := ρ') v]
  exact add_le_add le_rfl (rank_mono_x ker)

theorem block_diagonal_matrix_weight_equality : log_cubed_bound (weighted_sup_of_submodules (Matrix.fromBlocks v 0 0 v') U) =
    log_cubed_bound (weighted_sup_of_submodules v fun i => U (.inl i)) + log_cubed_bound (weighted_sup_of_submodules v' fun i => U (.inr i)) := by
  refine le_antisymm ?_ (block_matrix_weight_lower_bound v 0 v' U)
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    simp [Matrix.fromRows_mul]
  have e' : Matrix.fromRows (0 : Matrix ρ κ' ℤ) v' =
      Matrix.fromRows (0 : Matrix ρ ρ' ℤ) (1 : Matrix ρ' ρ' ℤ) * v' := by simp [Matrix.fromRows_mul]
  rw [← Matrix.fromCols_fromRows_eq_fromBlocks, total_rank_fromCols, e, e', ← total_rank_map_mul, ← total_rank_map_mul]
  refine le_trans (le_add_of_nonneg_right (rank_nonneg_matrix_rank_submodule _)) ((modular_law _ _).trans_le ?_)
  exact add_le_add (rank_le_of_map _ _) (rank_le_of_map _ _)
end Blocks

end entropy_decomposition_determinant.matrix_rank_step_function
