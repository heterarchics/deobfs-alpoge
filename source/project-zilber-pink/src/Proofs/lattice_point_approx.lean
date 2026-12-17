module
public import Proofs.sieve_limit_combination
public import Proofs.top_level_vanishing
public import Proofs.sieve_valuation_distance_bound
public import Proofs.pairing_approximation_equality
public import Proofs.sieve_valuation_limits
public import Proofs.valuation_nonnegativity_result

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lattice_point_approximation_main (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
      (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω),
      field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W →
    ∀ (k : equiv_relabeling_as_monodromy_matrix) (fast_growth_property global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) → (∀ α, loc_action k (W α) = W α) →
      fast_growth_property.Is (fun o α => X (pos α) o) → global_growth_estimate.Is (fun o α => W α o) → global_growth_estimate.is_compatible_with (fun o γ => X γ o) →
      fast_growth_property.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top (w.A.res p.1.P)) (global_growth_estimate.neg_2 (w.A.res p.1.P)) (w.field_map p (Λ.scaled_y0 X)) ∧
        fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) (global_growth_estimate.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (w.field_map p (Λ.scaled_y0 X) ⊞₂ global_growth_estimate.top (w.A.res p.1.P))) (w.field_map p (Λ.scaled_y0 X) ⊞₂ global_growth_estimate.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        k • w.field_map p (Λ.scaled_y0 X) = w.field_map p (Λ.scaled_y0 (extend_family_by_positions w X pos W)) ∧
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (fast_growth_property.top (w.A.res p.1.P)) (fast_growth_property.neg_2 (w.A.res p.1.P)) (w.field_map p (Λ.scaled_y0 X)) ∧
        ∀ C, module_generated_by_family w p W C → 0 ≤ fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) C := by
  obtain ⟨c1, h1⟩ := shifted_evaluation_bounds.large_sieve_main_theorem_large_sieve_valuation_limits hH
  obtain ⟨c2, h2⟩ := shifted_evaluation_bounds.vanishing_of_top_level hH
  obtain ⟨abs_le_one_cases, h3⟩ := shifted_evaluation_bounds.main_distance_bound_large_sieve_valuation_limits hH
  obtain ⟨main_result_step_three, h4⟩ := shifted_evaluation_bounds.main_approximation_equality hH
  obtain ⟨linear_bound_coefficient, h5⟩ := shifted_evaluation_bounds.main_large_theorem hH
  obtain ⟨main_result_final, reduction_coordinate_height_dichotomy⟩ := shifted_evaluation_bounds.main_nonnegativity_result hH
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X pos ω _ W hG k fast_growth_property global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab
  exact ⟨h1 c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG k fast_growth_property global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, h2 c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG k fast_growth_property global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, h3 c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG k fast_growth_property global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, h4 c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG k fast_growth_property global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, h5 c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG k fast_growth_property global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab, reduction_coordinate_height_dichotomy c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG k fast_growth_property global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
