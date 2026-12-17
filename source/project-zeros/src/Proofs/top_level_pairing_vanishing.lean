module
public import Proofs.field_structure_module_gen
import Proofs.independence_factorization
import Proofs.convex_set_binary_op
import Proofs.independent_family_props
import Proofs.vojta_zmod_two_decomposition
import Proofs.rat_approximation_structure
import Proofs.residual_pairing_preservation
import Proofs.isometry_predicate_property

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem vanishing_of_top_level (hH : uniform_nonempty_property L) :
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
      inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) (global_growth_estimate.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ X pos ω _ W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate _ _ _ h_wronskian_vanish h_remaining_hyp _
  haveI : w.W.IsDense := Ext.is_dense_field_ext _
  have hind : Indep (fun o γ => X γ o) (fun o α => W α o) := sc_butterfly_convolution.joint_valid_implies_independent hG.proper_analytic_action_22
  have hfix : stabilizer_of_coloring (fun o γ => X γ o) (Λ.def_height_bounds_and_constructions_3 X) := by
    intro g' hg
    unfold main_construction_data_additive_combinatorics_sieve.approximation_data_field_sieve_construction.def_height_bounds_and_constructions_3
    rw [smul_finite_sum]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) ((indep_pi_iff.1 hG.h_proper_analytic_15).1 γ)).mono (fun o o' h => congrFun h γ) g' hg
  have h0 : inner_product_form (Λ.def_height_bounds_and_constructions_3 X) (global_growth_estimate.top w.W) = 0 := by
    rw [h_wronskian_vanish.top]
    exact (indep_conditional_expectation_orthogonality hind hfix).2
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top w.W) (global_growth_estimate.tag_negate w.W) (Λ.def_height_bounds_and_constructions_3 X) := partition_block.separation_under_open_subset (stabilizer_of_coloring.sqrt_2 hfix h_remaining_hyp)
  have hu : field_surj_onto w.tomasking_structure (global_growth_estimate.top w.W) := by
    rw [h_wronskian_vanish.top]
    exact to_is_integral h_wronskian_vanish.depends_on
  have hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (global_growth_estimate.top w.W)) (w.field_map p (global_growth_estimate.tag_negate w.W)) := by
    simpa using scaled_top_bottom_pairing w.tomasking_structure p global_growth_estimate 1
  have h_main_bound_3 := (map_preserves_kernel_and_addition w.tomasking_structure p hu (element_of_type_B_satisfies_property global_growth_estimate) (partition_block.top_relation global_growth_estimate) (partition_block.top_relation global_growth_estimate) hk hr).2.1
  rw [← residual_preserves_top w.tomasking_structure p global_growth_estimate, h_main_bound_3, h0]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
