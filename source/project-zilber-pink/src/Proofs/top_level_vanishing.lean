module
public import Proofs.field_structure_predicates
import Proofs.independence_factorization
import Proofs.finset_sum_binary_operation
import Proofs.independent_family_props
import Proofs.vojta_zmod_two_decomposition
import Proofs.witt_vector_rat_approx
import Proofs.residual_pairing_preservation
import Proofs.galois_approximation_isometry

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem vanishing_of_top_level (hH : uniform_nonempty_property L) :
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
      fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) (global_growth_estimate.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X pos ω _ W hG k fast_growth_property global_growth_estimate _ _ _ h_wronskian_vanish h_remaining_hyp _
  haveI : w.W.IsDense := Ext.is_dense_field_ext _
  have hind : Indep (fun o γ => X γ o) (fun o α => W α o) := sc_butterfly_convolution.joint_valid_implies_independent hG.proper_analytic_action_13
  have hfix : stabilizer_of_coloring (fun o γ => X γ o) (Λ.scaled_y0 X) := by
    intro g' hg
    unfold main_construction_data_additive_combinatorics_sieve.compatible_family_truncated_gauge_approximation.scaled_y0
    rw [smul_finite_sum]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) ((indep_pi_iff.1 hG.h_proper_analytic_7).1 γ)).mono (fun o o' h => congrFun h γ) g' hg
  have h0 : fin_sum_inclusion (Λ.scaled_y0 X) (global_growth_estimate.top w.W) = 0 := by
    rw [h_wronskian_vanish.top]
    exact (indep_conditional_expectation_orthogonality hind hfix).2
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top w.W) (global_growth_estimate.neg_2 w.W) (Λ.scaled_y0 X) := partition_block.implies_block_move_decomposition (stabilizer_of_coloring.identity_lift_in_equivalence_class hfix h_remaining_hyp)
  have hu : field_surj_onto w.tomasking_structure (global_growth_estimate.top w.W) := by
    rw [h_wronskian_vanish.top]
    exact loc_implies_property h_wronskian_vanish.unit_avoidance_subset
  have hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (global_growth_estimate.top w.W)) (w.field_map p (global_growth_estimate.neg_2 w.W)) := by
    simpa using residual_preserves_pairing_of_scaled_components w.tomasking_structure p global_growth_estimate 1
  have h_main_bound_2 := (frobenius_map_preserves_structure w.tomasking_structure p hu (element_of_type_B_satisfies_property global_growth_estimate) (partition_block.weight_inverse_exists global_growth_estimate) (partition_block.weight_inverse_exists global_growth_estimate) hk hr).2.1
  rw [← residual_preserves_top w.tomasking_structure p global_growth_estimate, h_main_bound_2, h0]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
