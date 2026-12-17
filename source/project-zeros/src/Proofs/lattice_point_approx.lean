module
public import Proofs.sieve_limit_combination
public import Proofs.top_level_pairing_vanishing
public import Proofs.sieve_distance_bound
public import Proofs.main_approximation_equality
public import Proofs.large_sieve_valuation_limits
public import Proofs.valuation_sum_nonnegativity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lattice_point_approximation_main (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation)
      (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → product_finite_type → vec_mod_q w.D ω),
      field_structure_predicates K reindexed_Q a Λ X pos ω W →
    ∀ (k : equiv_relabeling_as_monodromy_matrix) (inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) → (∀ α, loc_action k (W α) = W α) →
      inductive_hypothesis_statement_inductive_bound_existence.Is (fun o α => X (pos α) o) → global_growth_estimate.Is (fun o α => W α o) → global_growth_estimate.is_compatible_with (fun o γ => X γ o) →
      inductive_hypothesis_statement_inductive_bound_existence.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top (w.A.res p.1.P)) (global_growth_estimate.tag_negate (w.A.res p.1.P)) (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) ∧
        inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) (global_growth_estimate.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (w.field_map p (Λ.def_height_bounds_and_constructions_3 X) ⊞₂ global_growth_estimate.top (w.A.res p.1.P))) (w.field_map p (Λ.def_height_bounds_and_constructions_3 X) ⊞₂ global_growth_estimate.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        k • w.field_map p (Λ.def_height_bounds_and_constructions_3 X) = w.field_map p (Λ.def_height_bounds_and_constructions_3 (extend_family_by_positions w X pos W)) ∧
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (inductive_hypothesis_statement_inductive_bound_existence.top (w.A.res p.1.P)) (inductive_hypothesis_statement_inductive_bound_existence.tag_negate (w.A.res p.1.P)) (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) ∧
        ∀ C, module_generated_by_family w p W C → 0 ≤ inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) C := by
  obtain ⟨c1, h1⟩ := shifted_evaluation_bounds.large_sieve_main_theorem_large_sieve_valuation_limits hH
  obtain ⟨c2, h2⟩ := shifted_evaluation_bounds.vanishing_of_top_level hH
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := shifted_evaluation_bounds.main_distance_bound_large_sieve_valuation_limits hH
  obtain ⟨four_element_fin_vector, h4⟩ := shifted_evaluation_bounds.main_approximation_equality hH
  obtain ⟨linear_bound_coefficient, h5⟩ := shifted_evaluation_bounds.main_large_theorem hH
  obtain ⟨main_result_9, reduction_coordinate_height_dichotomy⟩ := shifted_evaluation_bounds.main_nonnegativity_result hH
  refine ⟨c1 + c2 + matrix_divisibility_implies_subspace_preservation + four_element_fin_vector + linear_bound_coefficient + main_result_9, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ X pos ω _ W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab
  exact ⟨h1 c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, h2 c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, h3 c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, h4 c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, h5 c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, reduction_coordinate_height_dichotomy c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
