module

public import Proofs.valuation_approximation_decomposition
import Proofs.truncation_distance_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M N : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem asymptotic_distance_convergence (hM : M.top_val = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : matrix_step_filtration_foundations.pair_with_step_bound M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (z v)) → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α' →
      compatible_triple e c (fun m => choose_valuation_data p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((complex_place_gaussian_factor p T z).proj_map_x j' (0 : K) (choose_valuation_data p h j' 0 ϱ))
          ((choose_valuation_data p h j' 0 ϱ).map_gen_x.to_module_map ((complex_place_gaussian_factor p T z).proj_map_x j (0 : K) c)) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨f, hf⟩ := ((tendsto_normalized_limit p T z).eventually (Metric.ball_mem_nhds _ h3)).exists
  obtain ⟨j₀, sieve_bound⟩ := eventually_atTop.1 (submodule_filtration_floor_decomposition.asymptotic_distance_bound_under_approximation hM h ϱ f
    (construct_twisted_object (chain_threshold_structure.up_one_order_equiv K p) T z f).mk_step_function_data (inv_ne_zero ((chain_threshold_structure.up_one_order_equiv K p).lambda_Q_positive f).ne') h3)
  set ξ := ((chain_threshold_structure.up_one_order_equiv K p).Q f)⁻¹ • (construct_twisted_object (chain_threshold_structure.up_one_order_equiv K p) T z f).mk_step_function_data.martingale_from_chain (chain_threshold_structure.up_one_order_equiv K p) f
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (sieve_bound j hj e c τ hτ
    (fun u hu => submodule_filtration_floor_decomposition.step_b_monotone_bound_on_finite_set_variant T z f u fun v boolean_component_weight a => hu _ (hz v boolean_component_weight a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => ?_⟩
  have b := (inverse_isometry_lipschitz_one (choose_valuation_data p h j' 0 ϱ).map_gen_x).dist_le_mul (ξ.proj_map_x j (0 : K) c)
    ((complex_place_gaussian_factor p T z).proj_map_x j (0 : K) c)
  simp at b
  refine (dist_triangle4 _ (ξ.proj_map_x j' (0 : K) (choose_valuation_data p h j' 0 ϱ))
    ((choose_valuation_data p h j' 0 ϱ).map_gen_x.to_module_map (ξ.proj_map_x j (0 : K) c)) _).trans ?_
  linarith [martingale_type_via_monotone_linear_growth.dist_map_lipschitz (complex_place_gaussian_factor p T z) ξ j' (0 : K) (choose_valuation_data p h j' 0 ϱ), hj₁ j' hj',
    martingale_type_via_monotone_linear_growth.dist_map_lipschitz ξ (complex_place_gaussian_factor p T z) j (0 : K) c, dist_comm ξ (complex_place_gaussian_factor p T z), hf.le]

theorem distance_approximation_with_parameters (hM : M.top_val = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F)
    {α α' β β' : M.F} (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β)
    (hz : ∀ v ∈ T, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ j_lower_bound : ℕ) : ∃ ϱ ≥ j_lower_bound, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((complex_place_gaussian_factor p T z).proj_map_x j' (0 : K) (choose_valuation_data p H.orthogonality_pair j' 0 ϱ))
        ((choose_valuation_data p H.orthogonality_pair j' 0 ϱ).map_gen_x.to_module_map ((complex_place_gaussian_factor p T z).proj_map_x j (0 : K) (choose_valuation_data p hβ j θ' ϱ))) ≤ ε := by
  have e₁ := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization H.orthogonality_pair β).1 H.transitive_via.1
  have e₂ := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization H.orthogonality_pair β').1 H.transitive_via.2
  obtain ⟨hV, par⟩ := relation_pair_compatibility H.orthogonality_pair H.orthogonal_pair_3 e₁ e₂
  rw [op_commutativity β, op_commutativity β'] at hV par
  have l₁ := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.determinant_increases_distance H.orthogonal_pair_3 α
  have l₂ := step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.determinant_increases_distance H.orthogonal_pair_3 α'
  rw [inner_symm_normed_cone_structure β, inner_symm_normed_cone_structure β α'] at e₁
  rw [inner_symm_normed_cone_structure β', inner_symm_normed_cone_structure β' α'] at e₂
  have hα := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization hV α).2 (par α (xor_zero_implies_opposite_elements H.orthogonality_pair) (by unfold valid_params_probabilistic_independence_bounds; linarith))
  have hα' := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization hV α').2
    (par α' (xor_zero_implies_opposite_elements (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.symm H.orthogonality_pair)).symm (by unfold valid_params_probabilistic_independence_bounds; linarith))
  obtain ⟨h_finite_partition, J, left_kernel_of_one_minus_eps, Z_satisfies_relation⟩ := approximation_decomposition_existence_probabilistic_independence_bounds (p := p) hM H hβ (complex_place_gaussian_factor p T z)
    (fun t => limit_component_identity p T z t ▸ closeness_preserved_under_frobenius_sum p T z t hV hz) (0 : K) (half_pos hε)
  obtain ⟨j₂, refine⟩ := asymptotic_distance_convergence hM T z H.orthogonality_pair (max j_lower_bound h_finite_partition) (half_pos hε)
  obtain ⟨e, c, he, -, hc, hsum⟩ := Z_satisfies_relation _ (le_max_right j_lower_bound h_finite_partition) (max j₀ j₂)
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨⟨0, left_kernel_of_one_minus_eps⟩, Finset.mem_univ _⟩
    (hsum.trans_eq (by simp) : _ ≤ ∑ _i : Fin J, ε / 2)
  obtain ⟨j₁, hj₁⟩ := refine _ (le_max_right j₀ j₂) e (c i) _
    (fun m => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v boolean_component_weight a => he _ (hz v boolean_component_weight a))
    (fun a => he _ (hα a)) (fun a => he _ (hα' a)) (hc i)
  refine ⟨_, le_max_left _ _, _, le_max_left _ _, max j₀ j₁, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one (by exact_mod_cast left_kernel_of_one_minus_eps)).2 (by exact_mod_cast i.2)⟩,
    ((dist_triangle _ _ _).trans (add_le_add (hj₁ _ (le_max_right _ _))
      (((inverse_isometry_lipschitz_one _).dist_le_mul _ _).trans (by simpa using hi)))).trans_eq
      (add_halves ε)⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
