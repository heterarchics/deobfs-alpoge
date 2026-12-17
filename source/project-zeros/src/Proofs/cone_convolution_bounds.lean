module
public import Proofs.cone_measure_decomposition_2
public import Proofs.measurable_cone_partition
public import Proofs.cone_operation_admissibility
public import Proofs.cone_sum_interleaving
public import Proofs.cone_membership_construction
public import Proofs.pointwise_limit_ordering
public import Proofs.p_adic_grid_measure
public import Proofs.cone_set_integrability
public import Proofs.event_probability_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

private theorem cone_distance_bound_cone_evaluation_decomposition_3 {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (ha' : decreasing_truncated_sequence_prop n a') (hc' : decreasing_truncated_sequence_prop n c') (hE : uniform_random_variable (shifted_pair E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ v) ≤ √(defect_log p n a a') + √(defect_log p n c c') := by
  have hl := (single_update_comb_eq (p := p) hE v).1
  have h1 := cone_distance_squared_formula S ha ha' hl.fst_2
  have h2 := cone_distance_squared_formula S hc hc' hl.snd
  unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
  refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

private theorem cone_squared_norm_expansion_cone_evaluation_decomposition_3 {A C : ℕ → ℝ → ℝ≥0} (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hCA : ∀ i, ∀ μ ∈ open_interval_one_to_p p, C i μ ≤ A i μ) (hE : uniform_random_variable (shifted_pair E₁ E₂)) {Δ : Type} {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v))
    (s : OnePoint (ZMod p)) :
    norm_from_origin (cone_construction_cone_evaluation_decomposition_2 S n A C E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) ^ 2 = cross_sum_p_adic p n A A + cross_sum_p_adic p n C C + norm_from_origin (fibonacci_map_zmod_p p N y s) ^ 2 := by
  have hfix : stabilizer_of_coloring Z (fibonacci_map_zmod_p p N y s) := by
    refine norm_interpolation_bounds.interpolation_preserves_vanishing (fun v boolean_component_weight => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] using hy w hw
  have opaque_X_property_from_group_data : is_nonpositive_on_special_set (cone_construction_cone_evaluation_decomposition_2 S n A C E₁ E₂ s) := by
    unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
    exact module_map_teichmuller.product_mmf_pairing.sum_of_eqv_elements_is_eqv (cone_construction_is_cone S hA) (cone_construction_is_cone S hC) (single_update_comb_eq (p := p) hE s).1
  have h_g_invariant_transfer : stabilizer_of_coloring (shifted_pair E₁ E₂) (cone_construction_cone_evaluation_decomposition_2 S n A C E₁ E₂ s) := by
    have hu := (single_update_comb_eq (p := p) hE s).1
    exact cone_shift_subtraction_properties.indep_add_mem (stabilizer_of_coloring.mono (cone_matrix_frobenius_sieve.sieve_value_is_bounded S hA (uniform_random_variable.fst_2 hu)) (cone_integral_bounds.cone_membership_pair E₁ E₂ s).1)
      (stabilizer_of_coloring.mono (cone_matrix_frobenius_sieve.sieve_value_is_bounded S hC (uniform_random_variable.snd hu)) (cone_integral_bounds.cone_membership_pair E₁ E₂ s).2)
  have h0 : inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n A C E₁ E₂ s) (fibonacci_map_zmod_p p N y s) = 0 := inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds opaque_X_property_from_group_data h_g_invariant_transfer hfix
  have hn : norm_from_origin (cone_construction_cone_evaluation_decomposition_2 S n A C E₁ E₂ s) ^ 2 = cross_sum_p_adic p n A A + cross_sum_p_adic p n C C := by
    rw [← norm_sq_eq_sq_norm]
    exact cross_entropy_additivity_same_point S hA hA hC hC hCA hCA hE s
  rw [normed_smul_metric_space.norm_sq_expansion, h0, hn]
  ring

private theorem cone_pointwise_bound_cone_evaluation_decomposition {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ open_interval_one_to_p p, |(a m μ : ℝ) - a' m μ| ≤ δ) : defect_log p n a a' ≤ n * δ ^ 2 * (inverse_measure_on_Ico p).real (open_interval_one_to_p p) := by
  have hfin : IsFiniteMeasure (inverse_measure_on_Ico p) := module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := cone_set_is_measurable
  have key : ∀ i, l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' i)) ≤ δ ^ 2 * (inverse_measure_on_Ico p).real (open_interval_one_to_p p) := by
    intro i
    unfold l2_distance_squared
    have hle : ∀ μ, (((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ : ℝ≥0) : ℝ) - (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' i) μ : ℝ≥0)) ^ 2 ≤
        (open_interval_one_to_p p).indicator (fun _ => δ ^ 2) μ := by
      intro μ
      by_cases hμ : μ ∈ open_interval_one_to_p p
      · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
        have := h i μ hμ
        nlinarith [abs_le.1 this, sq_abs ((a i μ : ℝ) - a' i μ)]
      · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
    calc ∫ μ, (((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) μ : ℝ≥0) : ℝ) - (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' i) μ : ℝ≥0)) ^ 2 ∂inverse_measure_on_Ico p
        ≤ ∫ μ, (open_interval_one_to_p p).indicator (fun _ => δ ^ 2) μ ∂inverse_measure_on_Ico p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            ((integrable_const (δ ^ 2)).indicator complex_structure_sq) (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (inverse_measure_on_Ico p).real (open_interval_one_to_p p) := by
          rw [integral_indicator_const _ complex_structure_sq, smul_eq_mul, mul_comm]
  unfold defect_log
  calc ∑ i ∈ Finset.range n, l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' i))
      ≤ ∑ i ∈ Finset.range n, δ ^ 2 * (inverse_measure_on_Ico p).real (open_interval_one_to_p p) := Finset.sum_le_sum fun i _ => key i
    _ = n * δ ^ 2 * (inverse_measure_on_Ico p).real (open_interval_one_to_p p) := by simp [mul_assoc]

theorem cone_convolution_distance_bound (hW : prime_interval_and_condition_prop) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, decreasing_truncated_sequence_prop n (a v))
    (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s : OnePoint (ZMod p)) :
    dist (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) ^ 2 ≤ cone_integral_difference p n N a c := by
  obtain ⟨K, hK⟩ := cone_continuous_dependence (N := N) hW ha hc hac
  set L : ℝ := (inverse_measure_on_Ico p).real (open_interval_one_to_p p) with hL
  set D : ℝ := dist (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + √(cone_integral_difference p n N a c + K * δ) + 2 * √(K * δ) ∧
        0 ≤ cone_integral_difference p n N a c + K * δ := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_chi_mul, pairwise_disjoint_x, hUc, -, hst, hint, box_extension_bound, -, hconst, -⟩ :=
      cone_partition_approximation (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    have ha' : ∀ v, decreasing_truncated_sequence_prop n (a' v) := fun v => (hst v).1
    have hc' : ∀ v, decreasing_truncated_sequence_prop n (c' v) := fun v => (hst v).2
    obtain ⟨γ, φ, hγ, hφ, -, hfin, last_component_7, hnorm⟩ :=
      cone_main_existence_bound_cone_evaluation_decomposition_2 S hW ha' hc' hint hk hE h_chi_mul pairwise_disjoint_x hUc (fun v _ m i => hconst v m i) one_point_weighted_sum_probabilistic_independence_bounds hy
    have hUI : ∀ i, U i ⊆ open_interval_one_to_p p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_degree_2⟩ := cone_main_existence_and_bound S hW hk hE h_chi_mul pairwise_disjoint_x hUI γ hγ hφ
    have total_coeff_degree := h_degree_2 (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
    have height_product_bound_height_invariance_and_dependence := martingale_type_via_monotone_linear_growth.superadditive (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
      hsfin (cone_map_composition_cone_evaluation_decomposition N y).fin
    have hn := hnorm s
    have H' : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (c' (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂ y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
        (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) := cone_map_composition_cone_evaluation_decomposition N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v)
    have approx_result := H'.energy_minimizer_inequality hfin
    rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (s := (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) s), last_component_7 s] at approx_result
    have hfd := martingale_type_via_monotone_linear_growth.projection_distance_contraction (cone_measure_def S n N U γ φ E₁ E₂ ⊞₂ cone_element_from_finset N y)
      (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) s)
    rw [last_component_7 s, cone_max_via_embedding] at hfd
    have aux_result : norm_from_origin (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) =
        norm_from_origin (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := by
      rw [← cone_max_via_embedding, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
    rw [aux_result] at approx_result
    have bound_monotone_exponent := cone_squared_norm_upper_bound S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE one_point_weighted_sum_probabilistic_independence_bounds hy s
    rw [← cone_energy_identity hW ha' hc' hint] at bound_monotone_exponent
    have hA' := cone_upper_sum_in_cone (N := N) hW ha' hc' hint
    have hC' := cone_lower_sum_in_cone (N := N) hW ha' hc' hint
    have hT' := cone_squared_norm_expansion_cone_evaluation_decomposition_3 S hA' hC' (fun i μ hμ => (cone_upper_lower_interleave (N := N) hW ha' hc' hint i μ hμ).1) hE one_point_weighted_sum_probabilistic_independence_bounds hy s
    have h_sum_bound_16 : dist (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) ^ 2 ≤ cone_integral_difference p n N a' c' := by
      rw [dist_comm]
      have h0 : 0 ≤ dist (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s)
          (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := dist_nonneg
      nlinarith [hfd, approx_result, bound_monotone_exponent, hT', total_coeff_degree, height_product_bound_height_invariance_and_dependence, hn]
    obtain ⟨contrapositive_vanishing_witt_vector, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint box_extension_bound
    have h_e_eq_zero : 0 ≤ cone_integral_difference p n N a c + K * δ := by
      have := abs_le.1 contrapositive_vanishing_witt_vector
      nlinarith [sq_nonneg (dist (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s))]
    refine ⟨?_, h_e_eq_zero⟩
    have d1 : dist (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
      have h1 := martingale_type_via_monotone_linear_growth.projection_distance_contraction (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) s)
      rw [cone_max_via_embedding, cone_max_via_embedding] at h1
      have h2 := (cone_map_composition_cone_evaluation_decomposition N fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v).limit_is_lipschitz H'
      rw [Finset.sum_map] at h2
      simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point] at h2
      refine h1.trans (h2.trans ?_)
      have norm_inv_two_complex_le_one : ∑ _v ∈ N, 2 * √(n * δ ^ 2 * L) = (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← norm_inv_two_complex_le_one]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (cone_distance_bound_cone_evaluation_decomposition_3 S (ha v) (hc v) (ha' v) (hc' v) hE v).trans ?_
      rw [two_mul]
      exact add_le_add
        (Real.sqrt_le_sqrt (cone_pointwise_bound_cone_evaluation_decomposition fun m μ hμ => (box_extension_bound v m μ hμ).1))
        (Real.sqrt_le_sqrt (cone_pointwise_bound_cone_evaluation_decomposition fun m μ hμ => (box_extension_bound v m μ hμ).2))
    have d2 : dist (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) ≤
          √(cone_integral_difference p n N a c + K * δ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (h_sum_bound_16.trans (by linarith [(abs_le.1 contrapositive_vanishing_witt_vector).2]))
    have d3 : dist (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s)
        (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s) ≤ 2 * √(K * δ) := by
      refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (cone_distance_bound_cone_evaluation_decomposition_3 S hA' hC' (cone_upper_sum_in_cone hW ha hc hac) (cone_lower_sum_in_cone hW ha hc hac) hE s).trans ?_
      exact add_le_add (Real.sqrt_le_sqrt hKA) (Real.sqrt_le_sqrt hKC)
    have := dist_triangle4 (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
      (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a' c') (cone_lower_bound_cone_evaluation_decomposition_2 N a' c') E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s)
      (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s)
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := dist_nonneg
  set F : ℝ → ℝ := fun δ => (max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0) ^ 2 - K * δ
    with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF0 : F 0 = D ^ 2 := by
    simp [hF, hD0]
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (D ^ 2)) := by
    rw [← hF0]
    exact hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), F δ ≤ cone_integral_difference p n N a c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨h1, h2⟩ := key δ hδ.1 hδ.2.le
    simp only [hF]
    rcases le_total (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have hs := Real.sq_sqrt h2
      have hs0 := Real.sqrt_nonneg (cone_integral_difference p n N a c + K * δ)
      nlinarith
  exact le_of_tendsto hlim homogeneous_form_eval_diophantine_approximation_main_2

end additive_combinatorics_sieve.Cone
