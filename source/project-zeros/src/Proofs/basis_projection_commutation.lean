module

public import Proofs.foldl_distance_bound
public import Proofs.perm_group_action_commutes

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.basis_projection_commutation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W)

theorem commutation_of_single_basis_projection {Γ : Type} {B : partition_block} {G : product_finite_type → Γ} (hB : B.Is G) (hG : Loc G) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.core_morphism_map (single_step c.W' B ϱ y) = single_step W B ϱ (c.core_morphism_map y) := by
  simp only [single_step, c.additive_probabilistic_independence_bounds, c.nnonneg_smul, partition_block.tag_negate, c.map_preserves_group_smul, additive_combinatorics_sieve.finset_construction c B.I,
    partition_block.Is.top (W := c.W') hB, partition_block.Is.top (W := W) hB, c.localized_construction hG]

theorem commutation_of_multi_basis_projection {r : ℕ} (B : Fin (r + 1) → partition_block) {Γ : Fin (r + 1) → Type} {G : ∀ l, product_finite_type → Γ l}
    (hB : ∀ l, (B l).Is (G l)) (hG : ∀ l, Loc (G l)) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.core_morphism_map (foldl_step_construction c.W' B ϱ y) = foldl_step_construction W B ϱ (c.core_morphism_map y) := by
  unfold foldl_step_construction
  generalize (List.finRange (r + 1)).reverse = l
  induction l generalizing y with
  | nil => rfl
  | cons k l ih => simp only [List.foldl]; rw [ih, commutation_of_single_basis_projection c (hB k) (hG k)]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.basis_projection_commutation
