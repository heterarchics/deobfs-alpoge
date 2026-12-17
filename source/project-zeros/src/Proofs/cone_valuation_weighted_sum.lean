module
public import Proofs.measure_convolution_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_decomposition_weighted_sum
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

private theorem cone_smul_single {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (k : ℕ) {E : product_finite_type → ZMod (p ^ 1)} (hE : uniform_random_variable E) :
    additive_combinatorics_sieve.mollifier_function_construction S 1 (k • additive_combinatorics_sieve.Cone.truncate_at_j 1 γ) E = (k : ℝ≥0) • S.G γ 1 1 E := by
  unfold additive_combinatorics_sieve.mollifier_function_construction
  rw [Finset.range_one, finprod_singleton]
  have h1 : (k • additive_combinatorics_sieve.Cone.truncate_at_j 1 γ) 0 - (k • additive_combinatorics_sieve.Cone.truncate_at_j 1 γ) (0 + 1) = (k : ℝ≥0) • γ := by
    funext μ
    simp [additive_combinatorics_sieve.Cone.truncate_at_j, nsmul_eq_mul]
  have h2 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((k : ℝ≥0) • γ) = (k : ℝ≥0) • γ := by
    funext μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, hγ.2 μ hμ]
  rw [h1, h2]
  exact S.g_homogeneous_in_gamma hγ _ le_rfl hE

omit [Fact p.Prime] in
private theorem valuation_le_low_bound {a : finsupp_zmod_p_pow p 0} {d : ℕ} (ha : a ∈ entropy_decomposition_determinant.module_map_teichmuller.low p 0 d) :
    entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element a 1 ≤ entropy_decomposition_determinant.module_map_teichmuller.low p 0 d := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [Fact p.Prime] in
private theorem element_in_low_set {l d : ℕ} (h : l < d) : (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0) ∈ entropy_decomposition_determinant.module_map_teichmuller.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem cone_multi_index_decomposition {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (k : Fin (r + 1) → ℕ) (A : Fin (r + 1) → finsupp_zmod_p_pow p 0)
    (hA : ∀ α, is_initial_value (A α)) (E : product_finite_type → Fin (r + 1) → ZMod (p ^ 1))
    (hE : ∀ α, (fun ω => E ω α) = teichmuller_rep_eval ι (A α)) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S 1 (fun α => k α • additive_combinatorics_sieve.Cone.truncate_at_j 1 γ) E =
      span_of_finset_pairwise Finset.univ fun α => (k α : ℝ≥0) • S.canonical_lift_to_function γ ι (entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element (A α) 1) := by
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family
  congr 1
  funext α
  have fiberwise_indep : uniform_random_variable fun ω => E ω α := by
    rw [hE α]
    exact coordinate_of_element_is_polynomial (hA α)
  rw [cone_smul_single S hγ _ fiberwise_indep, S.constructed_object_at_coordinate_equals_G hγ (hA α) le_rfl, hE α]

private theorem elements_satisfy_condition (l : ℕ) : is_initial_value (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0) := by
  rw [is_unit_iff_nonzero_invariant]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduce_mod_p_probabilistic_independence_bounds_3, tensor_decomposition_constrained] at h1

private def weighted_sum_construction_pairing_nonnegativity_and_independence (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : finsupp_zmod_p_pow p 0 :=
  ∑ l : Fin (r + 1), (binomial_lower_triangular_matrix r (v : ZMod (p ^ (0 + 1))) α l) • (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0)

omit [Fact p.Prime] in
private theorem weighted_sum_diagonal_value (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (weighted_sum_construction_pairing_nonnegativity_and_independence (p := p) r v α) (α : ℕ) = 1 := by
  unfold weighted_sum_construction_pairing_nonnegativity_and_independence
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [binomial_lower_triangular_matrix]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem weighted_sum_satisfies_condition_pairing_nonnegativity_and_independence (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : is_initial_value (weighted_sum_construction_pairing_nonnegativity_and_independence (p := p) r v α) := by
  rw [is_unit_iff_nonzero_invariant]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduce_mod_p_probabilistic_independence_bounds_3, Finsupp.mapRange_apply, weighted_sum_diagonal_value, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [tensor_decomposition_constrained] at h1

omit [Fact p.Prime] in
private theorem evaluation_in_low_set (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    weighted_sum_construction_pairing_nonnegativity_and_independence (p := p) r v α ∈ entropy_decomposition_determinant.module_map_teichmuller.low p 0 (r + 1) := by
  unfold weighted_sum_construction_pairing_nonnegativity_and_independence
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (element_in_low_set l.2)

omit [Fact p.Prime] in
private theorem evaluation_functional_identity (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => binomial_power_matrix (v : ZMod (p ^ 1)) (index_split ι r ω) α) = teichmuller_rep_eval ι (weighted_sum_construction_pairing_nonnegativity_and_independence (p := p) r v α) := by
  funext ω
  unfold weighted_sum_construction_pairing_nonnegativity_and_independence teichmuller_rep_eval
  rw [conditional_lift_independence.binary_form_sum]
  simp [integral_step_def, binomial_power_matrix, Matrix.mulVec, dotProduct, cone_separation_and_measure.index_split]

theorem existence_cone_decomposition_open (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (v : option_int_type) :
    ∃ (c : Fin (r + 1) → ℝ≥0) (N : Fin (r + 1) → cost_structure p 0), (∀ i, N i ≤ low p 0 (r + 1)) ∧
      cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v = span_of_finset_pairwise Finset.univ fun i => c i • S.canonical_lift_to_function (combined_subspace U) ι (N i) := by
  have hγ : approximation_transfer_3 p (combined_subspace U) := integrable_indicator_set hUo.measurableSet hUI
  cases v with
  | none =>
    refine ⟨fun α => ((r - (Fin.rev α : ℕ) : ℕ) : ℝ≥0), fun α => entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element (single_finsupp_probabilistic_independence_bounds (α : ℕ)) 1,
      fun α => valuation_le_low_bound (element_in_low_set α.2), ?_⟩
    exact cone_multi_index_decomposition S hγ (fun α => r - (Fin.rev α : ℕ)) (fun α => single_finsupp_probabilistic_independence_bounds (α : ℕ))
      (fun α => elements_satisfy_condition α) (index_split ι r) (fun α => rfl)
  | some v =>
    refine ⟨fun α => ((r - (α : ℕ) : ℕ) : ℝ≥0), fun α => entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element (weighted_sum_construction_pairing_nonnegativity_and_independence r v α) 1,
      fun α => valuation_le_low_bound (evaluation_in_low_set r v α), ?_⟩
    exact cone_multi_index_decomposition S hγ (fun α => r - (α : ℕ)) (weighted_sum_construction_pairing_nonnegativity_and_independence r v) (weighted_sum_satisfies_condition_pairing_nonnegativity_and_independence r v) _ (evaluation_functional_identity v)

end spectral_character_approximation.cone_evaluation_bounds.cone_decomposition_weighted_sum
