module
public import Proofs.measure_convolution_construction
public import Proofs.cone_valuation_weighted_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem finite_product_preserves_relation {Ξ h_dense_subspace : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have hl : ∀ i ∈ s.toList, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.between_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.between_add_closed (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem open_set_relation_iteration (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (v : option_int_type) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)))
      (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v) := by
  obtain ⟨c, N, hN, he⟩ := spectral_character_approximation.cone_evaluation_bounds.cone_decomposition_weighted_sum.existence_cone_decomposition_open S (ι := ι) (r := r) hW hUo hUI h_theta_param_2 v
  rw [he]
  have h_le_two_s_minus_t := (S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)).1
  refine step_function_structure_entropy_decomposition_determinant.good_matrix_predicate.symm (finite_product_preserves_relation h_le_two_s_minus_t _ _ fun i _ => h_le_two_s_minus_t.mirror_smul_x ?_ _)
  exact S.ordering_below_low_bound (ι := ι) h_theta_param_2 (hN i)

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
