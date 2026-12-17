module
public import Proofs.rational_approximation_2
public import Proofs.probabilistic_independence_bounds_8
import Proofs.submodule_vanishing_filter
public import Proofs.schanuel_growth_parameters
public import Proofs.eventual_approximation_bounds
public import Proofs.probabilistic_independence_bounds_9
public import Proofs.rat_approximation_steps

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.main_comparison {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_3 : 7 * a' + 17 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be → ∃ C' : ℕ, C' = c + 192 ∧ (bounded_height_framework.schanuel_constants_2.paired_orthogonality d n C₀ j a c → bounded_height_framework.schanuel_constants_2.eventually_rat_approximation_pow4 d n C₀ j a' C')) := by
  obtain ⟨r, a₁, normalized_approx, h_m, hloc⟩ := bounded_height_framework.schanuel_constants_2.eventually_existence_of_r_a n h₀ (a' + 1) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c h_shift_bound => ?_⟩
  obtain ⟨C', h_c3, third_component_9⟩ := bounded_height_framework.schanuel_constants_2.rational_approximation_iteration (n := n) hA h₀ r 3 c (by omega) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    h,
    hloc,
    third_component_9,
    bounded_height_framework.schanuel_constants_2.frobenius_composition (n := n) hA h₀ 4 (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.density_increment_step n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_log_bound n h₀,
    bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 1 C' (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.seq1_times_lam_ge_one (a₁ + a' + 2) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_lam_one_le 3 (a' + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))] with s hs h hloc third_component_9 hcop hper small left_kernel_of_one_minus_eps one sc_inv_lam_pow_c 𝒮
  clear h_growth_bound_3 h_shift_bound normalized_approx h_m h_c3
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := axiom_of_choice_for_frequent_property shadow
  have hl := hs.lam_pos_parameter_bounds_inequalities
  obtain ⟨l', ne⟩ := exists_not_in_range_good_regime_eventual_bounds_2 (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) (index_shift_fn (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := box_existence (s.sc_lower_bound_sc_parameter_definitions n C₀ _) (s.sc_lower_bound_sc_parameter_definitions n C₀ _) ne
  have hXY := B.pair_AD_satisfies (s.sc_lower_bound_sc_parameter_definitions n C₀ _) (s.sc_lower_bound_sc_parameter_definitions n C₀ _)
  obtain ⟨hX, hY, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hXY
  have hW : uniform_random_variable (shift_label B.X (zmod_to_int_lift B.Y)) :=
    property_preserved_under_combination hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, h_schanuel⟩ := third_component_9 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (ex_upper_bound_probabilistic_independence_bounds_2 n j)) hy
  have frobenius_composition := hcop 𝒮 w _ _ (fun p => proj_onto_config_range B.Y ((bounded_height_framework.schanuel_constants_2.valuation_subring_ring_hom_quadratic_adjoin_valuation s) r • yo p B.X ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (𝒮 p).W (shift_label B.X (zmod_to_int_lift B.Y)))) hw le_rfl
    (by linarith [hs.J_le_two_J_sq])
  refine ⟨B.box_nat, w, hw, ((shadow.and_2_x h_schanuel).and_2_x frobenius_composition).mono ?_ ?_⟩
  · linarith [hs.succ_bound a', hs.w_antitone (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.w_pos (a' + 1),
      hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, galois_action_period, of_target⟩, hp₁⟩, hp₂⟩
  have weight : (bounded_height_framework.schanuel_constants_2.scale_param s) ^ r * dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (yo p B.X)) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a₁ + a' + 2) * s.lam := by
    rw [← hs.t_pow_times_shift r, mul_assoc]
    exact mul_le_mul_of_nonneg_left of_target (pow_pos hs.good_state_pos r).le
  have antitone_mul_le := mul_le_mul_of_nonneg_right (hs.w_antitone (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have mul_decay_bound := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have mul_decay_le := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have mul_succ_bound := mul_le_mul_of_nonneg_right (hs.succ_bound a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh galois_action_period).mono (by linarith)) hXY (by linarith [hs.g_le_one 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [dense_embedding_data.map_preserves_distance_core_morphism_isometry_2]
  exact hyh E hE
theorem _root_.bounded_height_framework.schanuel_constants_2.step_5a17_reduction {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_3 : 5 * a' + 17 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be → ∃ C' : ℕ, C' = c + 380 ∧ (bounded_height_framework.schanuel_constants_2.eventually_rat_approximation_pow4 d n C₀ j a c → bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c → bounded_height_framework.schanuel_constants_2.four_distinct_indices d n C₀ j a' C')) := by
  obtain ⟨a₁, normalized_approx, hloc⟩ := bounded_height_framework.schanuel_constants_2.box_approximation_with_delta n h₀ (a' + 1) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_shift_bound => ?_⟩
  obtain ⟨C₁, h_m, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.sum_rational_approximation hA h₀ 4 (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_c3, hQ⟩ := bounded_height_framework.schanuel_constants_2.eventual_rational_approximation (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    h,
    h',
    hloc,
    height_product_bound_height_invariance_and_dependence,
    hQ,
    bounded_height_framework.schanuel_constants_2.eventually_log_bound n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_condition n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_existence_E n h₀,
    bounded_height_framework.schanuel_constants_2.lower_bound_one_eventually n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 1 (c + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.seq1_times_lam_ge_one (a₁ + a' + 2) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_lam_one_le 1 (a' + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))]
    with s hs h h' hloc height_product_bound_height_invariance_and_dependence hQ small implies_sieve_eventually hat base left_kernel_of_one_minus_eps one sc_inv_lam_pow_c 𝒮
  clear h_growth_bound_3 h_shift_bound normalized_approx h_m h_c3
  set δ := (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := axiom_of_choice_for_frequent_property shadow
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have hq := s.sc_lower_bound_sc_parameter_definitions n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := exists_not_in_range_good_regime_eventual_bounds_2 (s.weight_function_sieve_bilinear_intersection_axioms n C₀ 1) (index_shift_fn (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := box_existence hq (s.sc_lower_bound_sc_parameter_definitions n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (zmod_to_int_lift B.Y) (implies_sieve_eventually 1 B.box_nat le_rfl)
    fun ω => (int_lift_abs_le_q _ ω).trans (by exact_mod_cast valuation_mono_divisor base (ex_lower_bound_good_regime_eventual_bounds n j))
  have rat_smul_apply := hG.smul hA s.s_eq_lam
  rw [hs.s_eq_lam, ← pow_succ'] at rat_smul_apply
  have range : 4 * (s.lam * ((bounded_height_framework.schanuel_constants_2.scale_param s) + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * ((bounded_height_framework.schanuel_constants_2.scale_param s) + 1) ≤ s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 := by gcongr; linarith [hs.good_state_sq_bound, hs.t]
    linarith [hs.lam_t_sq_bound, hs.two_pow_q_le_C (show 2 ≤ 4 by omega), hs.q_pow_ge_one 2]
  have hc := hs.two_pow_q_le_C (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, h_height_bound⟩ := height_product_bound_height_invariance_and_dependence y _ _ _ _ _ hy rat_smul_apply le_rfl (by linarith [hs.q_pow_ge_one 4])
    (by linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_3]) (by linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_3])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.lam_pow_strict_growth_good_regime_parameter_bounds_3 (show c + 1 < c + C₁ + 2 by omega), hs.lam_pow_strict_growth_good_regime_parameter_bounds_3 (show C₁ < c + C₁ + 2 by omega),
      hs.q_pow_ge_one (c + C₁ + 2)]
  have stabilizer_exists : ∀ p, ∃ cross_block_apply : (𝒮 p).W.M.F, stabilizer_of_fixed_point (prod_mk_2 B.X B.Y) cross_block_apply ∧ (approx_condition_D (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, zmod_equidistribution_main s E₁ (zmod_to_int_lift B.X) → zmod_equidistribution_main s E₂ (zmod_to_int_lift B.Y) →
        dist cross_block_apply (yh p E₁ ⊞₂ s.s_eq_lam • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a₁ * s.lam → norm_from_origin (proj_onto_special_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B cross_block_apply)) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a₁ * s.lam →
        norm_from_origin (proj_onto_special_set (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B cross_block_apply))) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a₁ * s.lam → ∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.Box_g6_eval) →
        dist (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B cross_block_apply)) ((𝒮 p).T.q j E) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam)) := fun p => by
    by_cases mid : approx_condition_D (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, holds_at_zero _, fun h => absurd h mid⟩
  choose cross_block_apply fix h_cross_block using stabilizer_exists
  obtain ⟨w, hw, -, -, h_schanuel⟩ := hQ 𝒮 B z _ cross_block_apply hq (s.sc_lower_bound_sc_parameter_definitions n C₀ _) (small _ (ex_upper_bound_probabilistic_independence_bounds_2 n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.lam_pow_strict_growth_good_regime_parameter_bounds_3 (show 4 < 5 by omega), hs.q_pow_ge_one 4]) fix
  refine ⟨B.box_dim, w, hw, almost_every_def.mono (((shadow.and_2_x lift).and_2_x h_height_bound).and_2_x h_schanuel) ?_ ?_⟩
  · linarith [hs.succ_bound a', hs.w_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.w_pos (a' + 1),
      hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, of_target⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := h_cross_block p mid
  obtain ⟨E₁, h_approx_condition⟩ := hat _ B.box_dim (Nat.le_add_left 1 _) p
  obtain ⟨E₂, h_prob_indep_bound⟩ := hat 1 B.box_nat le_rfl p
  have hz₀ : dist (A.fiber_map_x p.1 z) ((𝒮 p).map_2 (cross_block_apply p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ h_approx_condition h_prob_indep_bound
    rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2, dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dist_comm] at h₁
    have h₂ := shift_isometry (A.fiber_map_x p.1 y) (A.fiber_map_x p.1 (s.s_eq_lam • G)) ((𝒮 p).map_2 (yh p E₁))
      (s.s_eq_lam • (𝒮 p).map_2 ((𝒮 p).T.G j E₂))
    rw [adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hs.s_eq_lam, ← adelic_structure.proj_smul_x] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ h_prob_indep_bound) hl.le
    linarith [of_target E₁ h_approx_condition, hs.g_le_one 4, dist_triangle4 (A.fiber_map_x p.1 z) (A.fiber_map_x p.1 y ⊞₂ A.fiber_map_x p.1 (s.s_eq_lam • G))
      ((𝒮 p).map_2 (yh p E₁) ⊞₂ s.s_eq_lam • (𝒮 p).map_2 ((𝒮 p).T.G j E₂)) ((𝒮 p).map_2 (cross_block_apply p))]
  have mul_decay_bound := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have mul_decay_le := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have mul_succ_bound := mul_le_mul_of_nonneg_right (hs.succ_bound a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.loc_rename (locality_preserved_under_transform (construction_satisfies_property_good_regime_eventual_bounds hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.h_eqv_measurable j hj).eqv _ _ hE.1, ← (𝒮 p).map_preserves_distance_core_morphism_isometry_2, dense_embedding_data.map_preserves_group_action] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem _root_.bounded_height_framework.schanuel_constants_2.step_2a5_reduction {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_3 : 2 * a' + 5 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be → ∃ C' : ℕ, C' = c + 258 ∧ (bounded_height_framework.schanuel_constants_2.four_distinct_indices d n C₀ j a c → bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, normalized_approx, hloc⟩ := bounded_height_framework.schanuel_constants_2.eventually_distance_bound n h₀ (a' + 1) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c h_shift_bound => ?_⟩
  obtain ⟨C', h_m, third_component_9⟩ := bounded_height_framework.schanuel_constants_2.rational_approximation_iteration (n := n) hA h₀ r 5 c (by omega) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    h,
    hloc,
    third_component_9,
    bounded_height_framework.schanuel_constants_2.rational_point_approximation_refinement (n := n) hA h₀ 1 (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_log_bound n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_gap_bound_good_regime_eventual_bounds_3 n,
    bounded_height_framework.schanuel_constants_2.seq1_times_lam_ge_one (a' + 1) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_lam_one_le 2 (a' + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))] with s hs h hloc third_component_9 equivariant_data small hG one sc_inv_lam_pow_c 𝒮 V implies_sieve_eventually hV
  clear h_growth_bound_3 h_shift_bound normalized_approx h_m
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have hq := s.sc_lower_bound_sc_parameter_definitions n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := implies_sieve_eventually.1
  obtain ⟨g, l', exists_independent_single_family, move⟩ := rename_to_avoid_finite_set (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.h_eqv_measurable j hj).eqv) (locality_preserved_under_transform (construction_satisfies_property_good_regime_eventual_bounds hq l).1) g
  rw [show loc_rename g (zmod_to_int_lift (mv_polynomial_var_image _ l)) = zmod_to_int_lift (mv_polynomial_var_image _ l') from congrArg zmod_to_int_lift move] at lift'
  have hX := construction_satisfies_property_good_regime_eventual_bounds hq l'
  have ind := indep_of_disjoint_supports_probabilistic_independence_bounds (depends_on_singleton_modular_update_probability_2 _ l') hI (Finset.disjoint_singleton_left.2 exists_independent_single_family)
  choose E₀ h_disjoint_surj_2 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind implies_sieve_eventually hV
  obtain ⟨w, hw, h_schanuel⟩ := third_component_9 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) implies_sieve_eventually.1 (property_preserved_under_combination hX ind) (small _ (ex_upper_bound_probabilistic_independence_bounds_2 n _))
    (hy.g hA g)
  have h_mem_cast : s.s_eq_lam ≠ 0 := fun e => hl.ne' (by rw [← hs.s_eq_lam, e, NNReal.coe_zero])
  have lift_single_arg : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (2 * (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1)) (5 * (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1)) (s.s_eq_lam⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine almost_every_def.mono (almost_every_def.and_2_x lift' h_schanuel) (by linarith [hs.w_antitone (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : (bounded_height_framework.schanuel_constants_2.scale_param s) ^ r * dist (A.fiber_map_x p.1 (g • y)) ((𝒮 p).map_2 ((𝒮 p).T.q j (E₀ p))) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam := by
      rw [← hs.t_pow_times_shift r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (h_disjoint_surj_2 p)) (pow_pos hs.good_state_pos r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure s.s_eq_lam (A.fiber_map_x p.1 (s.s_eq_lam⁻¹ • w)) ((𝒮 p).map_2 ((𝒮 p).T.G (j + 1) E))
    rw [adelic_structure.proj_smul_x, smul_smul, mul_inv_cancel₀ h_mem_cast, one_smul, hs.s_eq_lam, ← adelic_structure.proj_smul_x] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have exists_val_special_element := hs.pos_bounded a'.succ_pos
  obtain ⟨G, h_modular_combination, modular_linear_combination⟩ := equivariant_data 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.norm_moment_bound _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.S_G_is _ hj).phi_satisfies_property E hE).step_mean⟩) implies_sieve_eventually (by linarith) (by linarith)
    (hw.smul hA s.s_eq_lam⁻¹) lift_single_arg
  refine ⟨G, h_modular_combination.mono le_rfl ?_, modular_linear_combination.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.s_eq_lam]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.lam_ge_1)
  all_goals linarith [hs.succ_bound a', hs.w_pos (a' + 1), hs.sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 1]
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
