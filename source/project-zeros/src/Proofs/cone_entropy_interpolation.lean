module
public import Proofs.cone_variance_bound
public import Proofs.cone_entropy_evaluation
public import Proofs.cone_relation_decomposition
public import Proofs.teichmuller_cone_decomposition
public import Proofs.cone_convolution_energy
public import Proofs.cone_integral_inequality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
open additive_combinatorics_sieve.Cone.cone_convolution_energy

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

theorem cone_main_lower_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) {L L' : product_finite_type → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (computable_bound_existence_established : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (pred_trace : ∀ μ ∈ U, t ≤ r μ) :
    m * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p r) (combined_subspace U) + t * integral_single p (combined_subspace U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (mollifier_function_construction S n (truncate_at_j n r) L) (cone_normalized_average S n N U m E₁ E₂) := by
  exact cone_main_inequality_cone_evaluation_decomposition_2 S hW hU hUI hlo h_ideal_factor hm hk hE boolean_component_weight hF hr computable_bound_existence_established ht pred_trace

theorem cone_interpolation_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) {L L' : product_finite_type → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (norm_bound_hypothesis : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    cross_sum_p_adic p n a (truncate_at_j m (combined_subspace U)) + cross_sum_p_adic p n c (truncate_at_j (m + 1) (combined_subspace U)) +
        θ * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L') (cone_normalized_average S n N U m E₁ E₂) := by
  classical
  set ξ := cone_normalized_average S n N U m E₁ E₂ with h_xi_def
  set κ := inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) with kappa_def
  set Φ := fun w => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ w with mobius_periodicity_diff
  set u := cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with hu_def
  set shift_erase := mollifier_function_construction S n (fun i μ => a i μ - θ * truncate_at_j (m + 1) (combined_subspace U) i μ) L ⊞₂
    mollifier_function_construction S n (fun i μ => c i μ - θ * truncate_at_j m (combined_subspace U) i μ) L' with h_complement_4
  set G := cross_sum_p_adic p n a (truncate_at_j m (combined_subspace U)) + cross_sum_p_adic p n c (truncate_at_j (m + 1) (combined_subspace U)) with h_zero_2
  have h_pos_n : 0 < N.card := by omega
  have valuation_bound_submodule_2 : (0 : ℝ) < N.card := by exact_mod_cast h_pos_n
  have hε0 : (0 : ℝ) < (N.card : ℝ)⁻¹ := inv_pos.mpr valuation_bound_submodule_2
  have epsilon_minus_one_mem : (N.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have h_nonneg_expression : 0 ≤ κ := by
    rw [kappa_def]
    exact integral_nonneg fun μ => by positivity
  have hsplit := cone_subtraction_decomposition S hW hU hUI hm hk hE hF ha hc hac hθ norm_bound_hypothesis
  have height_product_bound_height_invariance_and_dependence := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := ξ) (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z := θ • Φ v) (z' := shift_erase)
  have hlip := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := ξ) (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z := θ • u) (z' := θ • Φ v)
  have last_component_7 := scaled_energy_inequality S hW hU hUI hm hk hE boolean_component_weight θ hθ
  have hgen := cone_sum_bound_by_norm S hW hU hUI hm hk hE shift_erase
  have h_red := cone_squared_norm_identity_cone_evaluation_decomposition S hW hU hUI hm hk hE
  have dist_nonneg_2 := cone_distance_bound_cone_convolution_energy S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left dist_nonneg_2 θ.2
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, inner_product_form shift_erase (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => inner_product_form shift_erase (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw => cone_convolution_energy_bound S hW hU hUI hm hk hE hF ha hc hac hθ norm_bound_hypothesis (fun h => boolean_component_weight (h ▸ hw)))
    simpa [nsmul_eq_mul] using h
  have h_ratio_well_def : G - 2 * θ * m * κ ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ shift_erase) ξ := by
    have : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * (G - 2 * θ * m * κ)) ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, inner_product_form shift_erase (Φ w) :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ valuation_bound_submodule_2.ne', one_mul] at this
    exact this.trans hgen
  set r := norm_from_origin ξ with h_def_3
  have hr0 : 0 ≤ r := dist_nonneg
  set s := √κ with h_sigma_over_sqrt_m
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt h_nonneg_expression
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set ε := (N.card : ℝ)⁻¹ with set_eps
  have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
  have hr : r ≤ ((n : ℝ) + ε) * s := by
    have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
      rw [h_red, mul_pow, hss]
      exact mul_le_mul_of_nonneg_right hX h_nonneg_expression
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  have log_bound_8 : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [h_red]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      rw [← hss]; ring
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg h_siegel_exists (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hs0))
    linarith [key, this]
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith [height_product_bound_height_invariance_and_dependence, hlip, last_component_7, h_ratio_well_def, log_bound_8, hdr]

end additive_combinatorics_sieve.Cone
