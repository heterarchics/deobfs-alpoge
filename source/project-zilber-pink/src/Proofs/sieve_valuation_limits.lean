module
public import Proofs.field_structure_predicates
public import Proofs.residual_pairing_preservation
public import Proofs.field_pair_relation
public import Proofs.galois_approximation_isometry
public import Proofs.equidistribution_independence
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.independent_family_props
public import Proofs.row_update_invariants
public import Proofs.witt_vector_rat_approx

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

theorem finite_sum_preserves_relation_large_sieve_valuation_limits {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Ξ h_dense_subspace : W.M.F} (h_stabilizer_15 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (span_of_finset_pairwise s u) := by
  apply step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.zeta_triple_ordering_one h_stabilizer_15
  have h₁ := pairing_finset_sum Ξ s u
  have h₂ := pairing_finset_sum h_dense_subspace s u
  have h₀ : ∑ i ∈ s, (fin_sum_inclusion Ξ (u i) + fin_sum_inclusion h_dense_subspace (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hermitian_trace_form_symmetric Ξ, hermitian_trace_form_symmetric h_dense_subspace]; exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.theta_proportionality h_stabilizer_15 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [hermitian_trace_form_symmetric (span_of_finset_pairwise s u) Ξ, hermitian_trace_form_symmetric (span_of_finset_pairwise s u) h_dense_subspace]
  linarith

theorem main_large_theorem (hH : uniform_nonempty_property L) :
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
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (fast_growth_property.top (w.A.res p.1.P)) (fast_growth_property.neg_2 (w.A.res p.1.P)) (w.field_map p (Λ.scaled_y0 X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X pos ω _ W hG k fast_growth_property global_growth_estimate _ _ hBX _ _ h_galois_stab
  haveI : w.W.IsDense := w.is_dense_field_ext
  have hU : ∀ γ, proper_analytic_action_data (X γ) := (indep_pi_iff.1 hG.h_proper_analytic_7).1
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (fast_growth_property.top w.W) (fast_growth_property.neg_2 w.W) := field_pair_satisfies_condition w.tomasking_structure fast_growth_property
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ γ, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (fast_growth_property.top w.W) (fast_growth_property.neg_2 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      have hfix : probabilistic_independence_bounds.stabilizer_of_coloring (fun o α' => X (pos α') o) (Λ.part (pos α) (X (pos α))) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h α
      exact field_pair_implies_relation w.tomasking_structure fast_growth_property (modular_pair_constructions.is_implies_measurable hBX hfix)
    · have hfix : probabilistic_independence_bounds.stabilizer_of_coloring (fun o => ((fun γ' : {γ // γ ∉ Set.range pos} => X γ'.1 o), fun α => W α o))
          (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun (congrArg Prod.fst h) ⟨γ, hγ⟩
      exact (admissibility_of w.tomasking_structure fast_growth_property (Λ.valid_implies_well_formed _ _ (hU _)) (hfix.identity_lift_in_equivalence_class h_galois_stab)).1
  have existence_special_eigenvector : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (fast_growth_property.top w.W) (fast_growth_property.neg_2 w.W) (Λ.scaled_y0 X) :=
    finite_sum_preserves_relation_large_sieve_valuation_limits h_le_two_s_minus_t _ fun γ _ => valuation_bound_estimate_discriminant_solution_decomposition γ
  have htop : gamma_condition w.W (fun o α => X (pos α) o) = fast_growth_property.top w.W := by
    simp only [gamma_condition, partition_block.top]
    rw [show Setoid.ker (fun o α => X (pos α) o) = fast_growth_property.projection_2 from hBX]
  have hpu : field_surj_onto w.tomasking_structure (fast_growth_property.top w.W) := htop ▸ loc_implies_property (h := w.tomasking_structure) (partition_block.Is.unit_avoidance_subset hBX)
  have hr := residual_preserves_pairing_of_scaled_components w.tomasking_structure p fast_growth_property 1
  simp only [one_smul] at hr
  have hk := (frobenius_map_preserves_structure w.tomasking_structure p hpu (element_of_type_B_satisfies_property fast_growth_property) h_le_two_s_minus_t h_le_two_s_minus_t existence_special_eigenvector hr).1
  rwa [residual_preserves_top, residual_preserves_bottom] at hk

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
