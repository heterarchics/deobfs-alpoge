module
public import Proofs.cone_average_scaling
public import Proofs.cone_sum_bounds
public import Proofs.cone_sum_interleaving
public import Proofs.bilinear_form_identities
public import Proofs.inner_product_identities
public import Proofs.step_function_measurable_2
public import Proofs.integral_envelope_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.integral_envelope_and_step_function_decomposition

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

theorem cone_measurable_set_property (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) : (cone_normalized_average S n N U m E₁ E₂).martingale_integrable := by
  unfold cone_normalized_average cone_element_from_finset
  exact (limit_satisfies_property p _ _).fin.smul _

theorem cone_eval_at_point_eq (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (s : OnePoint (ZMod p)) :
    (cone_normalized_average S n N U m E₁ E₂).support_pair (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) =
      cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := by
  have transition_matrix_existence : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  unfold cone_normalized_average
  rw [martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, cone_max_via_embedding, cone_average_scaling_identity S hW hU hUI hm hk hE s, smul_smul, inv_mul_cancel₀ transition_matrix_existence, one_smul]

theorem cone_squared_norm_identity_cone_evaluation_decomposition (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) :
    norm_from_origin (cone_normalized_average S n N U m E₁ E₂) ^ 2 = (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p))), cone_eval_at_point_eq S hW hU hUI hm hk hE,
    cone_coefficient_and_variance_identities.quadratic_form_evaluation_identity S hU hUI hm hk hE]

theorem cone_sum_bound_by_norm (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (r : W.M.F) :
    (N.card : ℝ)⁻¹ * ∑ w ∈ N, inner_product_form r (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ r) (cone_normalized_average S n N U m E₁ E₂) := by
  unfold cone_normalized_average
  rw [inner_smul_right_normed_cone_structure]
  have h := cone_sum_bound_via_projection N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) r
  have h' : ∑ w ∈ N, inner_product_form r (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) =
      ∑ w ∈ N, inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) r :=
    Finset.sum_congr rfl fun w _ => inner_symm_normed_cone_structure _ _
  rw [h']
  push_cast
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem cone_variance_upper_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) : (cone_normalized_average S n N U m E₁ E₂).sup_value ≤ (1 - 2 * (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have main_theorem_assembly_3 := cone_coefficient_and_variance_identities.variance_decomposition_cone_coefficient_and_variance_identities S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := cone_coefficient_and_variance_identities.sum_of_squares_identity_cone_coefficient_and_variance_identities S hW hU hUI hm hk hE
  have aeval_homogeneous_scaling_span_integrality_transcendence : (cone_normalized_average S n N U m E₁ E₂).sup_value = (N.card : ℝ)⁻¹ * (cone_element_from_finset N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v)).sup_value := by
    simp [cone_normalized_average, martingale_type_via_monotone_linear_growth.sup_value, martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties, ENNReal.toReal_mul]
  have hc : ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) ((fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) v) (cone_element_from_finset N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v)) ≤
      ∑ _v ∈ N, (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) :=
    Finset.sum_le_sum fun v _ => cone_coefficient_and_variance_identities.variance_upper_bound_cone_coefficient_and_variance_identities S hW hU hUI hm hk hE v
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, main_theorem_assembly_3, hn]
  calc (N.card : ℝ)⁻¹ * (∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) ((fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) v) (cone_element_from_finset N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v)) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)))
      ≤ (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))) -
        (N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))) := by
        gcongr
    _ = (1 - 2 * (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
        field_simp
        ring

theorem cone_weighted_sum_inequality (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (θ : OnePoint (ZMod p) → ℝ≥0) (hθ : ∀ v ∈ N, θ v ≤ 1) :
    (∑ v ∈ N, (θ v : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) - (1 - 2 * (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) ≤
      ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (θ v • cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) (cone_normalized_average S n N U m E₁ E₂) - (cone_normalized_average S n N U m E₁ E₂).sup_value := by
  have hK : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have hε : 0 ≤ (N.card : ℝ)⁻¹ := by positivity
  have main_theorem_assembly_3 := cone_coefficient_and_variance_identities.variance_decomposition_cone_coefficient_and_variance_identities S (N := N) (U := U) (m := m) (E₁ := E₁) (E₂ := E₂)
  have hn := cone_coefficient_and_variance_identities.sum_of_squares_identity_cone_coefficient_and_variance_identities S hW hU hUI hm hk hE
  have aeval_homogeneous_scaling_span_integrality_transcendence : (cone_normalized_average S n N U m E₁ E₂).sup_value = (N.card : ℝ)⁻¹ * (cone_element_from_finset N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v)).sup_value := by
    simp [cone_normalized_average, martingale_type_via_monotone_linear_growth.sup_value, martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties, ENNReal.toReal_mul]
  have hcon : ∀ v, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (θ v • (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) v) (cone_normalized_average S n N U m E₁ E₂) =
      (N.card : ℝ)⁻¹ * martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (θ v • (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) v) (cone_element_from_finset N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v)) := by
    intro v
    unfold cone_normalized_average
    rw [martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties]
    push_cast
    rfl
  have key : ∀ v ∈ N, (θ v : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))) -
      ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) - martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) ((fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) v) (cone_element_from_finset N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v))) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (θ v • (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) v) (cone_element_from_finset N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v)) := by
    intro v boolean_component_weight
    have hc := cone_coefficient_and_variance_identities.variance_upper_bound_cone_coefficient_and_variance_identities S hW hU hUI hm hk hE v
    have h_theta_le_bound_2 : (θ v : ℝ) ≤ 1 := by exact_mod_cast hθ v boolean_component_weight
    have h_siegel_exists : (0 : ℝ) ≤ θ v := (θ v).2
    have h_product_result := martingale_type_via_monotone_linear_growth.sup_norm_continuous (cone_element_from_finset N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v)) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) 0 ((fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) v) (θ v) ⟨h_siegel_exists, h_theta_le_bound_2⟩
    beta_reduce at h_product_result
    rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, normed_smul_metric_space.inner_product_identities.geodesic_from_zero _ (hθ v boolean_component_weight)] at h_product_result
    nlinarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [hcon, ← Finset.mul_sum]
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, main_theorem_assembly_3, hn]
  have e1 : (N.card : ℝ)⁻¹ * ((∑ v ∈ N, (θ v : ℝ)) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)))) = (∑ v ∈ N, (θ v : ℝ)) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) := by
    field_simp
  have e2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)))) - (N.card : ℝ)⁻¹ * ((N.card : ℝ) ^ 2 * ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))) =
      (1 - 2 * (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
    field_simp
    ring
  have hm' := mul_le_mul_of_nonneg_left hsum hε
  nlinarith [e1, e2, hm']

theorem cone_independent_family_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂)) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, decreasing_truncated_sequence_prop n (a v))
    (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) (hac : ∀ v i, ∀ μ ∈ open_interval_one_to_p p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < cone_defect_term N (a - c) m μ) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s : OnePoint (ZMod p)) :
    inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n (cone_upper_bound N a c) (cone_lower_bound_cone_evaluation_decomposition_2 N a c) E₁ E₂ s)
                        (cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
        (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂
          y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_normalized_average S n N U m E₁ E₂) := by
  classical
  have transition_matrix_existence : (N.card : ℝ) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
  have h_eps_bound_7 : (N.card : ℝ)⁻¹ * N.card = 1 := inv_mul_cancel₀ transition_matrix_existence
  have epsilon_minus_one_mem := cone_coefficient_and_variance_identities.card_inv_le_one hk
  have hb := cone_coefficient_and_variance_identities.single_coefficient_property hU hUI hm 1 le_rfl (cone_coefficient_and_variance_identities.coefficient_succ_formula (U := U) m)
  have he := cone_coefficient_and_variance_identities.single_coefficient_property hU hUI hm 0 zero_le (cone_coefficient_and_variance_identities.coefficient_base_formula (U := U) m)
  have h_remainder_12 := cone_coefficient_and_variance_identities.pointwise_domination_of_coefficients (cone_coefficient_and_variance_identities.coefficient_base_formula (U := U) m) (cone_coefficient_and_variance_identities.coefficient_succ_formula (U := U) m)
    le_rfl zero_le
  have hmeas := cone_coefficient_and_variance_identities.indicator_measurable_and_bounded hU hUI
  set κ := inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) with hκ
  have extended_node_to_base : ∀ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (min (ω v) 1 • cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U))
        (truncate_at_j m (combined_subspace U)) E₁ E₂ v) (cone_normalized_average S n N U m E₁ E₂) +
      ((∑ i ∈ Finset.range m, (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v m)) (combined_subspace U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v m)) (combined_subspace U)) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (cone_normalized_average S n N U m E₁ E₂) := by
    intro v boolean_component_weight
    obtain ⟨ha', hc', h_bound_67, hsa, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := cone_subtraction_decomposition hU hUI hm (ha v) (hc v) (hac v) (hω v boolean_component_weight)
    set θ := min (ω v) 1 with hθ
    set a' := a v - θ • truncate_at_j (m + 1) (combined_subspace U) with a'_def
    set c' := c v - θ • truncate_at_j m (combined_subspace U) with h_def_c
    have h_theta_le_bound_2 : θ ≤ 1 := min_le_right _ _
    have theta_shift_ne_zero : decreasing_truncated_sequence_prop n (θ • truncate_at_j (m + 1) (combined_subspace U)) := cone_indicator_membership hU hUI hm h_theta_le_bound_2
    have theta_def_2 : decreasing_truncated_sequence_prop n (θ • truncate_at_j m (combined_subspace U)) := cone_indicator_membership hU hUI hm.le h_theta_le_bound_2
    have hx : cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v =
        θ • cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v ⊞₂ cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ v := by
      conv_lhs => rw [← hsa, ← eval2_homogeneous_scaling_compatible_embedding_lifting]
      rw [cone_image_additivity S theta_shift_ne_zero ha' theta_def_2 hc' hE, bilinear_construction_smul S hb he θ hE]
    have hy0 : 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (y v)) (cone_normalized_average S n N U m E₁ E₂) := by
      have h := cone_sum_bound_by_norm S hW hU hUI hm hk hE (y v)
      have h0 : ∑ w ∈ N, inner_product_form (y v) (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          rw [inner_symm_normed_cone_structure]
          exact inner_indep_families_zero one_point_weighted_sum_probabilistic_independence_bounds (bilinear_construction_validity S hb he hE w).1 (bilinear_construction_validity S hb he hE w).2 (hy v boolean_component_weight)
      rw [h0, mul_zero] at h
      exact h
    have hX := cone_sum_bound_by_norm S hW hU hUI hm hk hE (cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ v)
    have hP := cross_entropy_additivity_same_point S ha' hb hc' he h_bound_67 (fun i μ _ => h_remainder_12 i μ) hE v
    have hQ : ∀ w, w ≠ v → inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) =
        cross_sum_p_adic p n a' (truncate_at_j m (combined_subspace U)) + cross_sum_p_adic p n c' (truncate_at_j (m + 1) (combined_subspace U)) :=
      fun w hw => cross_entropy_additivity_distinct_points S ha' hb hc' he h_bound_67 (fun i μ _ => h_remainder_12 i μ) hE (Ne.symm hw)
    have hsum : ∑ w ∈ N, inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) =
        (cross_sum_p_adic p n a' (truncate_at_j (m + 1) (combined_subspace U)) + cross_sum_p_adic p n c' (truncate_at_j m (combined_subspace U))) +
          ((N.card : ℝ) - 1) * (cross_sum_p_adic p n a' (truncate_at_j m (combined_subspace U)) + cross_sum_p_adic p n c' (truncate_at_j (m + 1) (combined_subspace U))) := by
      have hsplit : ∀ w ∈ N, inner_product_form (cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w) =
          (cross_sum_p_adic p n a' (truncate_at_j m (combined_subspace U)) + cross_sum_p_adic p n c' (truncate_at_j (m + 1) (combined_subspace U))) +
            (if w = v then (cross_sum_p_adic p n a' (truncate_at_j (m + 1) (combined_subspace U)) + cross_sum_p_adic p n c' (truncate_at_j m (combined_subspace U))) -
              (cross_sum_p_adic p n a' (truncate_at_j m (combined_subspace U)) + cross_sum_p_adic p n c' (truncate_at_j (m + 1) (combined_subspace U))) else 0) := by
        intro w _
        by_cases hwv : w = v
        · subst hwv; rw [if_pos rfl, hP]; ring
        · rw [if_neg hwv, hQ w hwv, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' N v, if_pos boolean_component_weight]
      ring
    have auxiliary_hypotheses_bundle_implies_opaque_prop := pairing_step_function_decomposition hUI hm a' 1 (cone_coefficient_and_variance_identities.coefficient_succ_formula (U := U) m)
    have h_ae_zero := pairing_step_function_decomposition hUI hm a' 0 (cone_coefficient_and_variance_identities.coefficient_base_formula (U := U) m)
    have h_pairing_decomp := pairing_step_function_decomposition hUI hm c' 1 (cone_coefficient_and_variance_identities.coefficient_succ_formula (U := U) m)
    have h_pairing_step := pairing_step_function_decomposition hUI hm c' 0 (cone_coefficient_and_variance_identities.coefficient_base_formula (U := U) m)
    have h_g_le_a : ∀ i, a v i = (θ • truncate_at_j (m + 1) (combined_subspace U)) i + a' i := fun i => by
      conv_lhs => rw [← hsa]
      rfl
    have injection_witness : ∀ i, c v i = (θ • truncate_at_j m (combined_subspace U)) i + c' i := fun i => by
      conv_lhs => rw [← eval2_homogeneous_scaling_compatible_embedding_lifting]
      rfl
    have flow_update : ∀ i, i ≤ m → inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' i)) (combined_subspace U) + θ * κ := by
      intro i hi
      refine integral_decomposition_indicator_plus_remainder hU hUI (ha'.1 i) ⟨ha'.2.1.choose, fun μ => ha'.2.1.choose_spec i μ⟩ θ ?_
      rw [h_g_le_a i, Pi.smul_apply]
      unfold truncate_at_j
      rw [if_pos (by omega)]
    have matrix_for_polynomial_substitution : ∀ i, i < m → inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U) = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' i)) (combined_subspace U) + θ * κ := by
      intro i hi
      refine integral_decomposition_indicator_plus_remainder hU hUI (hc'.1 i) ⟨hc'.2.1.choose, fun μ => hc'.2.1.choose_spec i μ⟩ θ ?_
      rw [injection_witness i, Pi.smul_apply]
      unfold truncate_at_j
      rw [if_pos hi]
    have h_cv_eq_cm : c v m = c' m := by
      rw [injection_witness m]
      simp [truncate_at_j]
    have last_component_8 : ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' i)) (combined_subspace U) =
        ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => flow_update i (Finset.mem_range.1 hi).le, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h_continuous_3 : ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' i)) (combined_subspace U) =
        ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U) - m * θ * κ := by
      rw [Finset.sum_congr rfl fun i hi => matrix_for_polynomial_substitution i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have algebra_map_prod := flow_update m le_rfl
    rw [h_cv_eq_cm] at *
    have h1 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (cone_normalized_average S n N U m E₁ E₂) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v) (y v)
    have h2 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (cone_normalized_average S n N U m E₁ E₂) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v)
      (θ • cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n a' c' E₁ E₂ v)
    rw [← hx] at h2
    rw [hsum, auxiliary_hypotheses_bundle_implies_opaque_prop, h_ae_zero, h_pairing_decomp, h_pairing_step, last_component_8, h_continuous_3] at hX
    rw [Finset.sum_add_distrib]
    push_cast at hX ⊢
    have key : (N.card : ℝ)⁻¹ * (((∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) - m * θ * κ) +
        1 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' m)) (combined_subspace U) + (∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U) - m * θ * κ + 0 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' m)) (combined_subspace U))) +
        ((N.card : ℝ) - 1) * ((∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) - m * θ * κ + 0 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a' m)) (combined_subspace U)) +
          (∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U) - m * θ * κ + 1 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' m)) (combined_subspace U)))) =
        ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) + ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U) -
          2 * m * θ * κ + (N.card : ℝ)⁻¹ * (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v m)) (combined_subspace U) - θ * κ) +
          (1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' m)) (combined_subspace U) := by
      rw [algebra_map_prod]
      linear_combination (∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) +
        ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U) - 2 * m * θ * κ + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c' m)) (combined_subspace U)) * h_eps_bound_7
    linarith
  have total_coeff_degree : martingale_type_via_monotone_linear_growth.divisibility_relation (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => cone_construction_cone_evaluation_decomposition_2 S n (a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
        (c (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) E₁ E₂ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) ⊞₂
          y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (cone_normalized_average S n N U m E₁ E₂) =
      ∑ v ∈ N, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (cone_construction_cone_evaluation_decomposition_2 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) (cone_normalized_average S n N U m E₁ E₂) -
        (cone_normalized_average S n N U m E₁ E₂).sup_value := by
    unfold martingale_type_via_monotone_linear_growth.divisibility_relation
    rw [Finset.sum_map]
    simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
  have hcon := cone_weighted_sum_inequality S hW hU hUI hm hk hE (fun v => min (ω v) 1) (fun v _ => min_le_right _ _)
  have h_sum_le_sum_2 := Finset.sum_le_sum extended_node_to_base
  rw [Finset.sum_add_distrib] at h_sum_le_sum_2
  have hA := cone_upper_sum_in_cone hW ha hc hac (N := N)
  have hC := cone_lower_sum_in_cone hW ha hc hac (N := N)
  have hCA : ∀ i, ∀ μ ∈ open_interval_one_to_p p, cone_lower_bound_cone_evaluation_decomposition_2 N a c i μ ≤ cone_upper_bound N a c i μ := fun i μ hμ => (cone_upper_lower_interleave hW ha hc hac i μ hμ).1
  have b_le_approximation := cone_coefficient_and_variance_identities.single_coefficient_property hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (cone_coefficient_and_variance_identities.epsilon_coefficient_upper_formula (U := U) m _)
  have he_exists := cone_coefficient_and_variance_identities.single_coefficient_property hU hUI hm (N.card : ℝ≥0)⁻¹ epsilon_minus_one_mem (cone_coefficient_and_variance_identities.epsilon_coefficient_lower_formula (U := U) m _)
  have hb_applied := cone_coefficient_and_variance_identities.pointwise_domination_of_coefficients (cone_coefficient_and_variance_identities.epsilon_coefficient_lower_formula (U := U) m (N.card : ℝ≥0)⁻¹) (cone_coefficient_and_variance_identities.epsilon_coefficient_upper_formula (U := U) m _)
    le_rfl (cone_coefficient_and_variance_identities.card_inv_le_one_minus_card_inv hk)
  rw [cross_entropy_additivity_same_point S hA b_le_approximation hC he_exists hCA (fun i μ _ => hb_applied i μ) hE s,
    pairing_step_function_decomposition hUI hm _ _ (cone_coefficient_and_variance_identities.epsilon_coefficient_upper_formula m _), pairing_step_function_decomposition hUI hm _ _ (cone_coefficient_and_variance_identities.epsilon_coefficient_lower_formula m _), total_coeff_degree,
    NNReal.coe_sub epsilon_minus_one_mem]
  have htA : ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_upper_bound N a c i)) (combined_subspace U) +
      ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N a c i)) (combined_subspace U) =
      ∑ v ∈ N, ∑ i ∈ Finset.range m, (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => integral_split_upper_lower hW hU hUI ha hc hac i
  have h_key_result_3 : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_upper_bound N a c m)) (combined_subspace U) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N a c m)) (combined_subspace U) =
      ∑ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v m)) (combined_subspace U) + ∑ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v m)) (combined_subspace U) := by
    rw [integral_split_upper_lower (N := N) hW hU hUI ha hc hac m, Finset.sum_add_distrib]
  have h_bit_decode_eq := integral_envelope_identity hU hUI ha hc hac ω hω hg
  beta_reduce at hcon
  have hR : ∑ v ∈ N, ((∑ i ∈ Finset.range m, (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U))) -
        2 * m * ((min (ω v) 1 : ℝ≥0) : ℝ) * κ +
        (N.card : ℝ)⁻¹ * (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v m)) (combined_subspace U) - ((min (ω v) 1 : ℝ≥0) : ℝ) * κ) +
        (1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v m)) (combined_subspace U)) =
      (∑ v ∈ N, ∑ i ∈ Finset.range m, (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v m)) (combined_subspace U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v m)) (combined_subspace U) := by
    rw [eq_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hR] at h_sum_le_sum_2
  have hfin : (∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_upper_bound N a c i)) (combined_subspace U) +
        (1 - (N.card : ℝ)⁻¹) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_upper_bound N a c m)) (combined_subspace U)) +
      (∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N a c i)) (combined_subspace U) +
        (N.card : ℝ)⁻¹ * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (cone_lower_bound_cone_evaluation_decomposition_2 N a c m)) (combined_subspace U)) =
      ((∑ v ∈ N, ∑ i ∈ Finset.range m, (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v i)) (combined_subspace U) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v i)) (combined_subspace U))) -
        2 * m * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ +
        (N.card : ℝ)⁻¹ * ((∑ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a v m)) (combined_subspace U)) - (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * κ) +
        (1 - (N.card : ℝ)⁻¹) * ∑ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c v m)) (combined_subspace U)) +
      ((∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * (2 * m + 1 - (N.card : ℝ)⁻¹) * κ - (1 - 2 * (N.card : ℝ)⁻¹) * κ) := by
    linear_combination htA + (1 / 2 : ℝ) * h_key_result_3 + (1 / 2 - (N.card : ℝ)⁻¹) * h_bit_decode_eq
  push_cast
  linarith [h_sum_le_sum_2, hcon, hfin]


end additive_combinatorics_sieve.Cone
