module

public import Proofs.step_count_height_bounds
public import Proofs.product_distance_decomposition_2
public import Proofs.shifted_distance_inner_product
public import Proofs.admissible_density_projection
public import Proofs.finite_sum_convex_fubini
public import Proofs.convex_sum_pairing_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem box_index_bound (l : Fin (ceiling_step_count β r + 1)) : normalized_level_factor β r l ≤ 1 := by
  unfold normalized_level_factor total_step_count
  rcases Nat.eq_zero_or_pos (ceiling_step_count β r + 2 * r) with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (show ceiling_step_count β r - (l : ℕ) + r ≤ ceiling_step_count β r + 2 * r by omega)

theorem polynomial_eval_rewrite {Q : ℕ} [NeZero Q] (F : Φ × Fin (r + 1) → approximation_data_field_sieve_construction w (ZMod Q))
    (X : product_finite_type → integral_section_main Φ β r → ZMod Q) (hX : uniform_random_variable X) :
    (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X =
      (approximation_data_field_sieve_construction.iInf_mem_x fun x : integral_section_main Φ β r => approximation_data_field_sieve_construction.smul (normalized_level_factor β r x.2) (F x.1)).Y X := by
  classical
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun x o => X o x)).1 hX
  obtain ⟨ℒ, convex_set_exists, hsub, -, -⟩ := dense_subspace_product_distance hI
    (𝒦 := fun x => {y | ∃ a b : ℝ≥0, y = a • (F x.1).Y (fun o => X o x) ⊞₂ b • (0 : w.A.M.F)})
    (fun x => convex_hull_of_two_points _ _) (by
      rintro x y ⟨a, b, rfl⟩
      rw [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, op_zero_right]
      exact ⟨is_nonpositive_on_special_set.smul (zero_norm_implies_special_property ((F x.1).mean _ (hU x))) a,
        (fixed_set_of_cocycle_nonempty_closed _).1.smul a _ ((F x.1).fix _ (hU x))⟩)
  have hu : ∀ x : integral_section_main Φ β r, normalized_level_factor β r x.2 • (F x.1).Y (fun o => X o x) ∈ ℒ := fun x =>
    hsub x ⟨normalized_level_factor β r x.2, 0, by rw [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, op_zero_right]⟩
  show span_of_finset_pairwise Finset.univ (fun l => normalized_level_factor β r l • span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
    span_of_finset_pairwise Finset.univ fun x : integral_section_main Φ β r => normalized_level_factor β r x.2 • (F x.1).Y fun o => X o x
  rw [finite_sum_fubini convex_set_exists _ hu]
  exact finset_sum_congr_modular_pair_constructions fun l _ => additive_combinatorics_sieve.scalar_mul_sum_commutes _ _ _

end spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation
