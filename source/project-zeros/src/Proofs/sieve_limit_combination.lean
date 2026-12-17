module
public import Proofs.field_structure_module_gen
public import Proofs.residual_pairing_preservation
public import Proofs.field_pair_relation_properties
public import Proofs.isometry_predicate_property
public import Proofs.row_update_invariants
public import Proofs.convex_cone_partial_sums
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filter_limit_preserved_under_finite_combination {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Ξ h_dense_subspace : W.M.F} (h_stabilizer_36 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (span_of_finset_pairwise s u) := by
  apply step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.zeta_triple_ordering_one h_stabilizer_36
  have h₁ := pairing_finset_sum Ξ s u
  have h₂ := pairing_finset_sum h_dense_subspace s u
  have h₀ : ∑ i ∈ s, (inner_product_form Ξ (u i) + inner_product_form h_dense_subspace (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [inner_symm_normed_cone_structure Ξ, inner_symm_normed_cone_structure h_dense_subspace]; exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.choice_implies_existence h_stabilizer_36 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [inner_symm_normed_cone_structure (span_of_finset_pairwise s u) Ξ, inner_symm_normed_cone_structure (span_of_finset_pairwise s u) h_dense_subspace]
  linarith

theorem large_sieve_main_theorem_large_sieve_valuation_limits (hH : uniform_nonempty_property L) :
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
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top (w.A.res p.1.P)) (global_growth_estimate.tag_negate (w.A.res p.1.P)) (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ X pos ω _ W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate _ _ _ h_wronskian_vanish h_remaining_hyp _
  haveI : w.W.IsDense := w.tomasking_structure.is_dense_field_ext
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (global_growth_estimate.top w.W) (global_growth_estimate.tag_negate w.W) := field_pair_satisfies_condition w.tomasking_structure global_growth_estimate
  have h_det_unit : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.mp hG.h_proper_analytic_15).1
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ γ ∈ (Finset.univ : Finset ν),
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top w.W) (global_growth_estimate.tag_negate w.W) (Λ.part γ (X γ)) := by
    intro γ _
    have h_sum_elim_eq : measurable_wrt (X γ) (fun o γ' => X γ' o) := fun o o' h => congrFun h γ
    have hfix : stabilizer_of_coloring (fun o γ' => X γ' o) (Λ.part γ (X γ)) := stabilizer_of_coloring.mono (Λ.fix γ (X γ) (h_det_unit γ)) h_sum_elim_eq
    exact (admissibility_of w.tomasking_structure global_growth_estimate (Λ.apply_satisfies γ (X γ) (h_det_unit γ)) (stabilizer_of_coloring.sqrt_2 hfix h_remaining_hyp)).1
  have hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top w.W) (global_growth_estimate.tag_negate w.W) (Λ.def_height_bounds_and_constructions_3 X) := filter_limit_preserved_under_finite_combination h_le_two_s_minus_t Finset.univ valuation_bound_estimate_discriminant_solution_decomposition
  have htop : global_growth_estimate.top w.W = kernel_quotient_path_construction w.W (fun o α => W α o) := by
    have hB' : Setoid.ker (fun o α => W α o) = global_growth_estimate.block_to_move := h_wronskian_vanish
    unfold kernel_quotient_path_construction partition_block.top
    rw [hB']
  have hu : field_surj_onto w.tomasking_structure (global_growth_estimate.top w.W) := by
    rw [htop]
    exact to_is_integral h_wronskian_vanish.depends_on
  have hu' : field_surj_onto w.tomasking_structure (global_growth_estimate.tag_negate w.W) := element_of_type_B_satisfies_property global_growth_estimate
  have hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (global_growth_estimate.top w.W)) (w.field_map p (global_growth_estimate.tag_negate w.W)) := by
    simpa only [one_smul] using scaled_top_bottom_pairing w.tomasking_structure p global_growth_estimate 1
  have hk := (map_preserves_kernel_and_addition w.tomasking_structure p hu hu' h_le_two_s_minus_t h_le_two_s_minus_t hy hr).1
  rwa [residual_preserves_top w.tomasking_structure p global_growth_estimate, residual_preserves_bottom w.tomasking_structure p global_growth_estimate] at hk

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
