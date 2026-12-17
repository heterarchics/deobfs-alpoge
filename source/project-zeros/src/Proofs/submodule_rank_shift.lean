module
public import Proofs.mapped_step_submodule
import Proofs.matroid_filtration_valuation
import Proofs.submodule_lattice_operations_2
import Proofs.complete_metric_smul_module
import Proofs.matrix_linear_map_algebra
import Proofs.submodule_matrix_rank_properties
import Proofs.step_filtration_foundations
import Proofs.matrix_shift_submodule

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace shift_map_rank_additivity

theorem rank_additivity_join_meet {ι : Type} [Fintype ι] (X Y : M.Sub ι) :
    finite_strict_complete_distance.is_pow_of_succ (X ⊔ Y) + finite_strict_complete_distance.is_pow_of_succ (X ⊓ Y) = finite_strict_complete_distance.is_pow_of_succ X + finite_strict_complete_distance.is_pow_of_succ Y := by
  have e := valued_lattice.val_add_modular X Y
  rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold] at e
  exact e

theorem shift_map_index_shift {pair_relation_def k q : ℕ} (x : Fin (2 * pair_relation_def) → M.W) (i : Fin (2 * pair_relation_def)) (hi : (i : ℕ) + k < q) :
    base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q) x ⟨(i : ℕ) + k, hi⟩ = x i := by
  rw [mulVec_apply_x]
  simp only [poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega), one_smul]
  · intro b _ hb
    have : (i : ℕ) + k ≠ k + (b : ℕ) := fun e => hb (Fin.ext (by omega))
    rw [if_neg this, zero_smul]
  · simp

theorem shift_map_vanishes_beyond_range {pair_relation_def k q : ℕ} (x : Fin (2 * pair_relation_def) → M.W) (j : Fin q) (hj : k + 2 * pair_relation_def ≤ (j : ℕ)) :
    base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q) x j = 0 := by
  rw [mulVec_apply_x]
  simp only [poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (j : ℕ) ≠ k + (i : ℕ) := by have := i.isLt; omega
  rw [if_neg this, zero_smul]

theorem shift_map_bottom_is_bottom {pair_relation_def k q : ℕ} (nat_degree_le_k : k + 2 * pair_relation_def ≤ q) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q) (⊥ : M.Sub (Fin q)) = ⊥ := by
  ext x
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    have hi : (i : ℕ) + k < q := by have := i.isLt; omega
    rw [← shift_map_index_shift x i hi, h]
    rfl
  · intro h
    rw [h]
    funext j
    rw [mulVec_apply_x]
    simp

theorem mapped_top_meet_step_is_bottom {pair_relation_def k q : ℕ} :
    (⊤ : M.Sub (Fin (2 * pair_relation_def))).map (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q) ⊓
      (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((k + 2 * pair_relation_def : ℕ) : ℝ) = ⊥ := by
  ext y
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, step_shift,
    additive_combinatorics_sieve.product_submodule_membership_additive_combinatorics_sieve]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hT⟩
    funext j
    by_cases hj : k + 2 * pair_relation_def ≤ (j : ℕ)
    · exact shift_map_vanishes_beyond_range x j hj
    · have hpos : ¬ (((k + 2 * pair_relation_def : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≤ 0) := by
        have : ((j : ℕ) : ℝ) < ((k + 2 * pair_relation_def : ℕ) : ℝ) := by exact_mod_cast (show (j : ℕ) < k + 2 * pair_relation_def by omega)
        linarith
      have h := hT j
      rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_neg hpos, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at h
      exact congrFun h ()
  · intro h
    subst h
    refine ⟨⟨0, Submodule.zero_mem _, ?_⟩, fun j => ?_⟩
    · funext j
      rw [mulVec_apply_x]
      simp
    · exact Submodule.zero_mem _

theorem rank_additivity_with_step {pair_relation_def k q : ℕ} {Y : M.Sub (Fin q)}
    (hY : Y ≤ (⊤ : M.Sub (Fin (2 * pair_relation_def))).map (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q)) :
    finite_strict_complete_distance.is_pow_of_succ (Y ⊔ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((k + 2 * pair_relation_def : ℕ) : ℝ)) =
      finite_strict_complete_distance.is_pow_of_succ Y + finite_strict_complete_distance.is_pow_of_succ ((truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((k + 2 * pair_relation_def : ℕ) : ℝ)) := by
  have e := rank_additivity_join_meet Y ((truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((k + 2 * pair_relation_def : ℕ) : ℝ))
  have hb : Y ⊓ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((k + 2 * pair_relation_def : ℕ) : ℝ) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hY).trans (mapped_top_meet_step_is_bottom (pair_relation_def := pair_relation_def) (k := k) (q := q)).le)
  rw [hb, finite_strict_complete_distance.rank_bot_zero] at e
  linarith

end shift_map_rank_additivity

theorem rank_difference_preserved_under_map {pair_relation_def k q : ℕ} (nat_degree_le_k : k + 2 * pair_relation_def ≤ q) (A B : M.Sub (Fin (2 * pair_relation_def))) :
    finite_strict_complete_distance.is_pow_of_succ (mapped_submodule_with_step q pair_relation_def k A) - finite_strict_complete_distance.is_pow_of_succ (mapped_submodule_with_step q pair_relation_def k A ⊓ mapped_submodule_with_step q pair_relation_def k B) =
      finite_strict_complete_distance.is_pow_of_succ A - finite_strict_complete_distance.is_pow_of_succ (A ⊓ B) := by
  set φ := poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q
  set T := (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((k + 2 * pair_relation_def : ℕ) : ℝ)
  have hU : ∀ C : M.Sub (Fin (2 * pair_relation_def)), C.map φ ≤ (⊤ : M.Sub (Fin (2 * pair_relation_def))).map φ :=
    fun C => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono φ le_top
  have existence_of_differentiable_determinant_function := shift_map_rank_additivity.shift_map_bottom_is_bottom (M := M) nat_degree_le_k
  have e1 := shift_map_rank_additivity.rank_additivity_join_meet (mapped_submodule_with_step q pair_relation_def k A) (mapped_submodule_with_step q pair_relation_def k B)
  have hsup : mapped_submodule_with_step q pair_relation_def k A ⊔ mapped_submodule_with_step q pair_relation_def k B = (A ⊔ B).map φ ⊔ T := by
    simp only [mapped_submodule_with_step]
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
    rw [sup_sup_sup_comm, sup_idem]
  rw [hsup] at e1
  have e2 := shift_map_rank_additivity.rank_additivity_with_step (hU (A ⊔ B))
  have eval_rename_sum_inr_eq_aeval_map : finite_strict_complete_distance.is_pow_of_succ (mapped_submodule_with_step q pair_relation_def k B) = finite_strict_complete_distance.is_pow_of_succ (B.map φ) + finite_strict_complete_distance.is_pow_of_succ T := shift_map_rank_additivity.rank_additivity_with_step (hU B)
  have bounded_rational_projection_from_linear_map := shift_map_rank_additivity.rank_additivity_join_meet A B
  rw [cocycle_rotation_degree_bounds.rank_map_of_ker_trivial existence_of_differentiable_determinant_function] at e2 eval_rename_sum_inr_eq_aeval_map
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds
