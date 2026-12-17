module
public import Proofs.centroid_norm_bound
public import Proofs.p_adic_grid_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime]

theorem cone_set_is_open (hW : prime_interval_and_condition_prop) : IsOpen (support_interval p) := by
  rw [hW.1 p]
  exact isOpen_Ioo

theorem cone_open_approximation (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ support_interval p ∧ (inverse_measure_on_Ico p).real (V \ U) < ρ := by
  haveI := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p_adic_measure_is_finite (p := p)
  obtain ⟨V₀, h_v0_property_3, v_bound, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := inverse_measure_on_Ico p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  refine ⟨V₀ ∩ support_interval p, v_bound.inter (cone_set_is_open hW), fun x hx => ⟨h_v0_property_3 hx, hUI hx⟩, Set.inter_subset_right, ?_⟩
  have hle : inverse_measure_on_Ico p ((V₀ ∩ support_interval p) \ U) ≤ inverse_measure_on_Ico p (V₀ \ U) :=
    measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)
  exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt)

theorem cone_distance_bound_by_measure (hW : prime_interval_and_condition_prop) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (h_field_cond : V ⊆ support_interval p) :
    l2_distance_squared p (indicator_nnreal_module_map_teichmuller V) (indicator_nnreal_module_map_teichmuller U) ≤ (p : ℝ) ^ 2 * (inverse_measure_on_Ico p).real (V \ U) ∧
      l2_distance_squared p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller V) ≤ (p : ℝ) ^ 2 * (inverse_measure_on_Ico p).real (V \ U) := by
  haveI := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p_adic_measure_is_finite (p := p)
  have existence_special_eigenvector : ∀ μ, ((indicator_nnreal_module_map_teichmuller V μ : ℝ) - indicator_nnreal_module_map_teichmuller U μ) ^ 2 ≤ (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ := by
    intro μ
    by_cases hμU : μ ∈ U
    · have h_is_integral_17 := hUV hμU
      rw [Set.indicator_of_notMem fun h => h.2 hμU]
      unfold indicator_nnreal_module_map_teichmuller
      rw [Set.indicator_of_mem hμU, Set.indicator_of_mem h_is_integral_17]
      simp
    · by_cases h_is_integral_17 : μ ∈ V
      · rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨h_is_integral_17, hμU⟩)]
        unfold indicator_nnreal_module_map_teichmuller
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_mem h_is_integral_17]
        have h1 := spectrum_member_strict_bounds hW (h_field_cond h_is_integral_17)
        rw [Real.coe_toNNReal _ (by linarith [h1.1])]
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [h1.1, h1.2]
      · rw [Set.indicator_of_notMem fun h => h_is_integral_17 h.1]
        unfold indicator_nnreal_module_map_teichmuller
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_notMem h_is_integral_17]
        simp
  have hint : Integrable ((V \ U).indicator fun _ => (p : ℝ) ^ 2) (inverse_measure_on_Ico p) :=
    (integrable_const _).indicator (hV.diff hU)
  have complex_sign_to_zmod2 : ∫ μ, (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ ∂inverse_measure_on_Ico p = (p : ℝ) ^ 2 * (inverse_measure_on_Ico p).real (V \ U) := by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]
  constructor
  · unfold l2_distance_squared
    rw [← complex_sign_to_zmod2]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall existence_special_eigenvector)
  · unfold l2_distance_squared
    rw [← complex_sign_to_zmod2]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun μ => ?_)
    show ((indicator_nnreal_module_map_teichmuller U μ : ℝ) - indicator_nnreal_module_map_teichmuller V μ) ^ 2 ≤ _
    rw [show ((indicator_nnreal_module_map_teichmuller U μ : ℝ) - indicator_nnreal_module_map_teichmuller V μ) ^ 2 = ((indicator_nnreal_module_map_teichmuller V μ : ℝ) - indicator_nnreal_module_map_teichmuller U μ) ^ 2 by ring]
    exact existence_special_eigenvector μ

theorem inverse_card_bound {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have k_at_least_three : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) k_at_least_three
  push_cast
  linarith

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)} {m : ℕ} {U : Set ℝ}

theorem cone_scaling_identity_cone_evaluation_decomposition (hW : prime_interval_and_condition_prop) {V : Set ℝ} (hV : IsOpen V) (h_field_cond : V ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (cone_step_function S n m (indicator_nnreal_module_map_teichmuller V) E₁ E₂) s = (N.card : ℝ≥0) • cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ (indicator_nnreal_module_map_teichmuller V) E₁ E₂ s := by
  have hε := inverse_card_bound hk
  have epsilon_minus_one_mem : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine norm_interpolation_bounds.norm_equality_implies_point_equality ?_ (centroid_norm_bound S hW hV h_field_cond hm hk hE s)
  have bound_monotone_exponent := cone_sum_energy_upper_bound S hW hV.measurableSet h_field_cond hm hk hE s
  rw [← indicator_convex_combination_identity S V epsilon_minus_one_mem s, cone_scaled_energy_identity S hW hV.measurableSet h_field_cond hm hε hE (N.card : ℝ≥0) s]
  refine bound_monotone_exponent.trans (le_of_eq ?_)
  have transition_matrix_existence : (N.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
    exact this.ne'
  rw [NNReal.coe_sub epsilon_minus_one_mem]
  push_cast
  field_simp
  ring

theorem cone_sup_lower_bound (hW : prime_interval_and_condition_prop) (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula ((N.card : ℝ≥0) • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 ≤
      fin_sum_inclusion (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) s)
        ((N.card : ℝ≥0) • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) := by
  have hε := inverse_card_bound hk
  have epsilon_minus_one_mem : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  have transition_matrix_existence : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have prob_ind_bounds := cone_property_indicator_subset hW hU hUI
  have key : fibonacci_map_zmod_p p N (cone_step_function S n m (indicator_nnreal_module_map_teichmuller U) E₁ E₂) s =
      (N.card : ℝ≥0) • cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ (indicator_nnreal_module_map_teichmuller U) E₁ E₂ s := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with h_rho_def_2
    have hρ : 0 < ρ := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (Fact.out : p.Prime).pos
      positivity
    obtain ⟨V, hVo, hUV, h_field_cond, h_finite_dim_sub⟩ := cone_open_approximation hW hU hUI (div_pos hρ hp0)
    obtain ⟨h_distance_bound, h_cone_dist_bound⟩ := cone_distance_bound_by_measure hW hU hVo.measurableSet hUV h_field_cond
    have h_j_bound_2 : (p : ℝ) ^ 2 * (inverse_measure_on_Ico p).real (V \ U) ≤ ρ := by
      rw [lt_div_iff₀ hp0] at h_finite_dim_sub
      linarith
    have g_in_v := cone_property_indicator_subset hW hVo.measurableSet h_field_cond
    have hb : 0 ≤ δ / (2 * N.card) := by positivity
    have num_den_bound : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
      rw [h_rho_def_2]
      field_simp
    have almost_every : ∀ v, dist (cone_step_function S n m (indicator_nnreal_module_map_teichmuller U) E₁ E₂ v) (cone_step_function S n m (indicator_nnreal_module_map_teichmuller V) E₁ E₂ v) ≤ δ / (2 * N.card) := by
      intro v
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [distance_cone_step S prob_ind_bounds g_in_v hm hE v, ← num_den_bound]
      have h0 : 0 ≤ l2_distance_squared p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller V) := integral_nonneg fun _ => sq_nonneg _
      nlinarith [h_cone_dist_bound, h_j_bound_2]
    have h_t_zero_beyond_m : dist (cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ (indicator_nnreal_module_map_teichmuller V) E₁ E₂ s)
        (cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ (indicator_nnreal_module_map_teichmuller U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [distance_convex_combination S g_in_v prob_ind_bounds hm epsilon_minus_one_mem hE s, ← num_den_bound]
      have h0 : 0 ≤ l2_distance_squared p (indicator_nnreal_module_map_teichmuller V) (indicator_nnreal_module_map_teichmuller U) := integral_nonneg fun _ => sq_nonneg _
      have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
        nlinarith [NNReal.coe_nonneg (1 - (N.card : ℝ≥0)⁻¹)]
      have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast epsilon_minus_one_mem
        nlinarith [NNReal.coe_nonneg (N.card : ℝ≥0)⁻¹]
      nlinarith [h_distance_bound, h_j_bound_2]
    calc dist (fibonacci_map_zmod_p p N (cone_step_function S n m (indicator_nnreal_module_map_teichmuller U) E₁ E₂) s)
          ((N.card : ℝ≥0) • cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ (indicator_nnreal_module_map_teichmuller U) E₁ E₂ s)
        ≤ dist (fibonacci_map_zmod_p p N (cone_step_function S n m (indicator_nnreal_module_map_teichmuller U) E₁ E₂) s) (fibonacci_map_zmod_p p N (cone_step_function S n m (indicator_nnreal_module_map_teichmuller V) E₁ E₂) s) +
            dist (fibonacci_map_zmod_p p N (cone_step_function S n m (indicator_nnreal_module_map_teichmuller V) E₁ E₂) s)
              ((N.card : ℝ≥0) • cone_convex_combination S n m (N.card : ℝ≥0)⁻¹ (indicator_nnreal_module_map_teichmuller U) E₁ E₂ s) := dist_triangle _ _ _
      _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
          refine add_le_add ((lipschitz_homomorphism_fiber_function.lipschitz_orthogonal_lift_decomposition N s).trans (Finset.sum_le_sum fun v _ => almost_every v)) ?_
          rw [cone_scaling_identity_cone_evaluation_decomposition S hW hVo h_field_cond hm hk hE s, normed_smul_metric_space.dist_smul_nnreal]
          exact mul_le_mul_of_nonneg_left h_t_zero_beyond_m (NNReal.coe_nonneg _)
      _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
          field_simp
          ring
  rw [← indicator_convex_combination_identity S U epsilon_minus_one_mem s] at key
  have strict_fderiv_matrix_exp : fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m (N.card : ℝ≥0)⁻¹) (cone_split_remainder U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := key
  rw [strict_fderiv_matrix_exp, norm_sq_eq_sq_norm]

end additive_combinatorics_sieve.Cone
