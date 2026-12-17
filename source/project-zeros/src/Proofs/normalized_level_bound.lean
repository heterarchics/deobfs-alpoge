module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.product_family_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem box_index_bound (β : ℝ) (r : ℕ) (l : Fin (ceiling_step_count β r + 1)) : normalized_level_factor β r l ≤ 1 := by
  unfold normalized_level_factor
  refine div_le_one_of_le₀ ?_ (by positivity)
  unfold total_step_count
  exact_mod_cast (show ceiling_step_count β r - (l : ℕ) + r ≤ ceiling_step_count β r + 2 * r by omega)

theorem scaled_preservation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q : ℕ} [NeZero q]
    {y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)} {S Λ e : ℝ} (hΛ : 0 ≤ Λ) (he : 0 ≤ e)
    (h : valuation_ordering_property y S Λ e) :
    valuation_ordering_property (lift_scaled_box (β := β) y) S ((ceiling_step_count β r + 1) * Λ) ((ceiling_step_count β r + 1) * e) := by
  have hl : ∀ l : Fin (ceiling_step_count β r + 1), valuation_ordering_property (approximation_data_field_sieve_construction.smul (normalized_level_factor β r l) y) S Λ e := fun l => by
    have ht : ((normalized_level_factor β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast box_index_bound β r l
    exact monotone_predicate_height_bounds_3 (smul_preserves_property_predicate_height_bounds _ h) (mul_le_of_le_one_left hΛ ht) (mul_le_of_le_one_left he ht)
  have hp := product_family_property_lift hl
  push_cast at hp
  exact pullback_predicate_height_bounds _ hp

end spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound
