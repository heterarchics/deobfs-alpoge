module

public import Proofs.reindexing_error_bounds
public import Proofs.gauss_sum_transfer
public import Proofs.box_sum_elim_swap
public import Proofs.free_lattice_evaluation_bounds
public import Proofs.pi_type_equiv_invariance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.extension_existence_and_fiber_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_product_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem existence_of_structured_object_asymptotic_complexity_existence {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → grid_function_type}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (group_span_via_action : sigma_sieve_data w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) :
    ∃ s : approximation_data_admissible_function_sieve w sc h η (Sum.elim P (cap_threshold θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      s.y = box_sum_swap_and_le_bounds.box_sum_elim_swap_map (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) group_span_via_action.st.y := by
  refine ⟨{ ζ := fun
              | .inl i => group_span_via_action.st.ζ (.inr i)
              | .inr i => group_span_via_action.st.ζ (.inl i)
            good := fun
              | .inl i => group_span_via_action.st.good (.inr i)
              | .inr i => group_span_via_action.st.good (.inl i)
            y := box_sum_swap_and_le_bounds.box_sum_elim_swap_map (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) group_span_via_action.st.y
            rat := predicate_preserved_under_map (matrix_word_data.equiv_is_valid _) group_span_via_action.st.rat
            Z_satisfies_relation := ?_ }, rfl⟩
  intro X hX
  have hX' := composition_preserves_property_predicate_height_bounds
    (matrix_word_data.equiv_is_valid (box_sum_swap_and_le_bounds.box_sum_elim_swap_equiv (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e))) X hX
  have hn := group_span_via_action.st.Z_satisfies_relation _ hX'
  have key := spectral_character_approximation.sieve_construction_estimates.pi_congr_invariance.pi_congr_equiv_invariance (Equiv.sumComm σ σ) (fun α => (group_span_via_action.st.ζ α).toapproximation_data_field_sieve_construction) _ hX'
  rw [← key] at hn
  refine le_of_eq_of_le ?_ hn
  congr 1
  show approximation_data_field_sieve_construction.max_of_equivariance_maps _ X = approximation_data_field_sieve_construction.max_of_equivariance_maps _ _
  unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
  congr 1
  funext k
  rcases k with i | i <;> rfl

theorem existence_with_le_bounds {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → grid_function_type}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (group_span_via_action : sigma_sieve_data w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    ∃ s : approximation_data_admissible_function_sieve w sc h η (Sum.elim P (cap_threshold θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      valuation_ordering_property s.y S Λ em ∧
      (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.field_sieve_data sc (Q k) (approx_bound_fn h η P k.1),
          Le zmod_sum_type_constructions.zmod_add_projection (approximation_data_field_sieve_construction.iInf_mem_x fun k => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (reindex_boxed_vector N s.y)
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, structure_with_cell_distance_bound w sc (2 ^ e₃) (approx_bound_fn h η P k.1), (∀ k, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ k)) →
        Le (shift_by_integer_map (zmod_sum_type_constructions.extend_by_zero_to_sum (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (reindex_boxed_vector N s.y) (approximation_data_field_sieve_construction.iInf_mem_x fun k => (ζ k).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  obtain ⟨hk, hu⟩ := box_sum_swap_and_le_bounds.main_le_bound_pair group_span_via_action N
  obtain ⟨s, hs⟩ := existence_of_structured_object_asymptotic_complexity_existence group_span_via_action
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    exact pullback_predicate_height_bounds (matrix_word_data.equiv_is_valid _) group_span_via_action.mod
  · rw [hs]
    exact hk
  · rw [hs]
    exact hu

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.extension_existence_and_fiber_construction
