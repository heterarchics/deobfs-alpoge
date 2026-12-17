module
public import Proofs.rational_approximation_regime
public import Proofs.inductive_density_approximation
import Proofs.submodule_coloring_predicate
public import Proofs.schanuel_growth_parameters
public import Proofs.eventual_approximation_bounds
public import Proofs.probabilistic_independence_bounds_10
public import Proofs.witness_level_approximation

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.scaled_cardinality {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_growth_bound_2 : 7 * a' + 17 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be → ∃ C' : ℕ, C' = c + 192 ∧ (bounded_height_framework.schanuel_constants_2.paired_relation_structure d n C₀ j a c → bounded_height_framework.schanuel_constants_2.level_4_approximation_property d n C₀ j a' C')) := by
  obtain ⟨r, a₁, normalized_approx, h_m, hloc⟩ := bounded_height_framework.schanuel_constants_2.existence_of_approximation_params n h₀ (a' + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c h_shift_bound_3 => ?_⟩
  obtain ⟨C', h_c3, third_component_7⟩ := bounded_height_framework.schanuel_constants_2.eventually_inductive_step_good_regime_eventual_bounds_3 (n := n) hA h₀ r 3 c (by omega) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    h,
    hloc,
    third_component_7,
    bounded_height_framework.schanuel_constants_2.distance_bound_for_approximants_probabilistic_independence_bounds (n := n) hA h₀ 4 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.inductive_step_density n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_for_large_C0 n h₀,
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 1 C' (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.times_lam_ge_one (a₁ + a' + 2) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_lam_one_le 3 (a' + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))] with s hs h hloc third_component_7 hcop hper small left_kernel_of_one_minus_eps one sc_inv_lam_pow_c 𝒮
  clear h_growth_bound_2 h_shift_bound_3 normalized_approx h_m h_c3
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := axiom_of_choice_for_approximate_existence shadow
  have hl := hs.lam_pos_parameter_bounds_inequalities
  obtain ⟨l', ne⟩ := exists_not_in_range_good_regime_eventual_bounds_3 (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) (trace_JAJA (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := box_existence_from_inequality (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ _) ne
  have hXY := B.equiv_extension_preserves_injectivity (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ _)
  obtain ⟨hX, hY, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  have hW : proper_analytic_action_data (coprimality_of_Z_up B.X (inv_apply_2 B.Y)) :=
    independent_shift_preserves_property hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, h_schanuel⟩ := third_component_7 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (ex_plus_one_le_2n_plus_51 n j)) hy
  have distance_bound_for_approximants_probabilistic_independence_bounds := hcop 𝒮 w _ _ (fun p => preserves_truncation B.Y ((bounded_height_framework.schanuel_constants_2.t_pow_r_eq s) r • yo p B.X ⊞₂ s.lam_eq • gamma_condition (𝒮 p).W (coprimality_of_Z_up B.X (inv_apply_2 B.Y)))) hw le_rfl
    (by linarith [hs.J_le_two_J_sq])
  refine ⟨B.box_nat, w, hw, ((shadow.tower_le_prod h_schanuel).tower_le_prod distance_bound_for_approximants_probabilistic_independence_bounds).mono ?_ ?_⟩
  · linarith [hs.step_decay a', hs.w_antitone (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.w_pos (a' + 1),
      hs.antitone_good_regime_parameter_bounds_3 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, affine_transform, Z_satisfies_relation⟩, hp₁⟩, hp₂⟩
  have weight : (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ r * dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo p B.X)) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a₁ + a' + 2) * s.lam := by
    rw [← hs.t_power_times_shift r, mul_assoc]
    exact mul_le_mul_of_nonneg_left Z_satisfies_relation (pow_pos hs.good_state_pos r).le
  have antitone_mul_le := mul_le_mul_of_nonneg_right (hs.w_antitone (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have mul_decay_bound := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have mul_decay_le := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have mul_succ_bound := mul_le_mul_of_nonneg_right (hs.step_decay a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh affine_transform).mono (by linarith)) hXY (by linarith [hs.g_le_one 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [dense_embedding_data.embedding_is_isometry]
  exact hyh E hE
theorem _root_.bounded_height_framework.schanuel_constants_2.four_R_le_A1R {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_growth_bound_2 : 5 * a' + 17 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be → ∃ C' : ℕ, C' = c + 380 ∧ (bounded_height_framework.schanuel_constants_2.level_4_approximation_property d n C₀ j a c → bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c → bounded_height_framework.schanuel_constants_2.four_distinct_indices d n C₀ j a' C')) := by
  obtain ⟨a₁, normalized_approx, hloc⟩ := bounded_height_framework.schanuel_constants_2.dense_box_approximation_refined n h₀ (a' + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c h_shift_bound_3 => ?_⟩
  obtain ⟨C₁, h_m, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.binary_sum_rational_existence hA h₀ 4 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₂, h_c3, hQ⟩ := bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_in_box (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    h,
    h',
    hloc,
    height_product_bound_height_invariance_and_dependence,
    hQ,
    bounded_height_framework.schanuel_constants_2.eventually_for_large_C0 n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_satisfies_good_regime_eventual_bounds n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_exists_E n h₀,
    bounded_height_framework.schanuel_constants_2.lower_bound_one_eventually n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 1 (c + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.times_lam_ge_one (a₁ + a' + 2) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_lam_one_le 1 (a' + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))]
    with s hs h h' hloc height_product_bound_height_invariance_and_dependence hQ small nilpotent_vector_in_span hat base left_kernel_of_one_minus_eps one sc_inv_lam_pow_c 𝒮
  clear h_growth_bound_2 h_shift_bound_3 normalized_approx h_m h_c3
  set δ := (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := axiom_of_choice_for_approximate_existence shadow
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have hq := s.sc_field_size_at_least_two n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := exists_not_in_range_good_regime_eventual_bounds_3 (s.weight_function_sieve_bilinear_intersection_axioms n C₀ 1) (trace_JAJA (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := box_existence_from_inequality hq (s.sc_field_size_at_least_two n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (inv_apply_2 B.Y) (nilpotent_vector_in_span 1 B.box_nat le_rfl)
    fun ω => (zmod_lift_abs_le_q _ ω).trans (by exact_mod_cast counting_function_monotone_in_k base (ex_at_least_one n j))
  have rat_smul_apply := hG.smul hA s.lam_eq
  rw [hs.lam_eq, ← pow_succ'] at rat_smul_apply
  have range : 4 * (s.lam * ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 := by gcongr; linarith [hs.good_state_sq_bound, hs.t]
    linarith [hs.lam_t_sq_bound, hs.two_pow_q_leq_C (show 2 ≤ 4 by omega), hs.q_pow_ge_one 2]
  have hc := hs.two_pow_q_leq_C (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, h_height_bound_2⟩ := height_product_bound_height_invariance_and_dependence y _ _ _ _ _ hy rat_smul_apply le_rfl (by linarith [hs.q_pow_ge_one 4])
    (by linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_4]) (by linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_4])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.lambda_power_antitone (show c + 1 < c + C₁ + 2 by omega), hs.lambda_power_antitone (show C₁ < c + C₁ + 2 by omega),
      hs.q_pow_ge_one (c + C₁ + 2)]
  have stabilizer_exists : ∀ p, ∃ cross_block_apply : (𝒮 p).W.M.F, stabilizer_of_coloring (pair_height_add B.X B.Y) cross_block_apply ∧ (approx_condition_D (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, zmod_equidistribution_main s E₁ (inv_apply_2 B.X) → zmod_equidistribution_main s E₂ (inv_apply_2 B.Y) →
        dist cross_block_apply (yh p E₁ ⊞₂ s.lam_eq • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a₁ * s.lam → p_adic_norm_formula (proj_onto_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B cross_block_apply)) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a₁ * s.lam →
        p_adic_norm_formula (proj_onto_set (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B cross_block_apply))) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a₁ * s.lam → ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Box_g6_eval) →
        dist (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B cross_block_apply)) ((𝒮 p).T.q j E) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam)) := fun p => by
    by_cases mid : approx_condition_D (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, holds_for_zero_good_regime_eventual_bounds _, fun h => absurd h mid⟩
  choose cross_block_apply fix h_cross_block using stabilizer_exists
  obtain ⟨w, hw, -, -, h_schanuel⟩ := hQ 𝒮 B z _ cross_block_apply hq (s.sc_field_size_at_least_two n C₀ _) (small _ (ex_plus_one_le_2n_plus_51 n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.lambda_power_antitone (show 4 < 5 by omega), hs.q_pow_ge_one 4]) fix
  refine ⟨B.box_dim, w, hw, weight_exception_sum_bound.mono (((shadow.tower_le_prod lift).tower_le_prod h_height_bound_2).tower_le_prod h_schanuel) ?_ ?_⟩
  · linarith [hs.step_decay a', hs.w_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.w_pos (a' + 1),
      hs.antitone_good_regime_parameter_bounds_3 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, Z_satisfies_relation⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := h_cross_block p mid
  obtain ⟨E₁, h_approx_condition⟩ := hat _ B.box_dim (Nat.le_add_left 1 _) p
  obtain ⟨E₂, h_prob_indep_bound⟩ := hat 1 B.box_nat le_rfl p
  have hz₀ : dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ h_approx_condition h_prob_indep_bound
    rw [← (𝒮 p).embedding_is_isometry, dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dist_comm] at h₁
    have h₂ := shift_preserves_distance_orthogonal_shift_algebra (A.field_map p.1 y) (A.field_map p.1 (s.lam_eq • G)) ((𝒮 p).core_morphism_map (yh p E₁))
      (s.lam_eq • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E₂))
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, hs.lam_eq, ← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ h_prob_indep_bound) hl.le
    linarith [Z_satisfies_relation E₁ h_approx_condition, hs.g_le_one 4, dist_triangle4 (A.field_map p.1 z) (A.field_map p.1 y ⊞₂ A.field_map p.1 (s.lam_eq • G))
      ((𝒮 p).core_morphism_map (yh p E₁) ⊞₂ s.lam_eq • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E₂)) ((𝒮 p).core_morphism_map (cross_block_apply p))]
  have mul_decay_bound := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have mul_decay_le := mul_le_mul_of_nonneg_right (hs.f_strict_decay (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have mul_succ_bound := mul_le_mul_of_nonneg_right (hs.step_decay a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.loc_action (locality_preserved_under_transform (shift_preserves_property_good_regime_eventual_bounds hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.h_eqv_measurable j hj).eqv _ _ hE.1, ← (𝒮 p).embedding_is_isometry, dense_embedding_data.group_smul_x] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem _root_.bounded_height_framework.schanuel_constants_2.step_2a5_reduction {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_growth_bound_2 : 2 * a' + 5 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be → ∃ C' : ℕ, C' = c + 258 ∧ (bounded_height_framework.schanuel_constants_2.four_distinct_indices d n C₀ j a c → bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_probabilistic_independence_bounds d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, normalized_approx, hloc⟩ := bounded_height_framework.schanuel_constants_2.distance_bound_via_E0 n h₀ (a' + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c h_shift_bound_3 => ?_⟩
  obtain ⟨C', h_m, third_component_7⟩ := bounded_height_framework.schanuel_constants_2.eventually_inductive_step_good_regime_eventual_bounds_3 (n := n) hA h₀ r 5 c (by omega) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    h,
    hloc,
    third_component_7,
    bounded_height_framework.schanuel_constants_2.rational_approximation_step_probabilistic_independence_bounds_5 (n := n) hA h₀ 1 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_for_large_C0 n h₀,
    bounded_height_framework.schanuel_constants_2.eventually_bound_on_G n,
    bounded_height_framework.schanuel_constants_2.times_lam_ge_one (a' + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_lam_one_le 2 (a' + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))] with s hs h hloc third_component_7 equivariant_data small hG one sc_inv_lam_pow_c 𝒮 V nilpotent_vector_in_span hV
  clear h_growth_bound_2 h_shift_bound_3 normalized_approx h_m
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have hq := s.sc_field_size_at_least_two n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := nilpotent_vector_in_span.1
  obtain ⟨g, l', entropy_dual_neg, move⟩ := exists_transformed_element_outside_finset (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.h_eqv_measurable j hj).eqv) (locality_preserved_under_transform (shift_preserves_property_good_regime_eventual_bounds hq l).1) g
  rw [show loc_action g (inv_apply_2 (submodule_finite_support_basis _ l)) = inv_apply_2 (submodule_finite_support_basis _ l') from congrArg inv_apply_2 move] at lift'
  have hX := shift_preserves_property_good_regime_eventual_bounds hq l'
  have ind := indep_of_disjoint_index_sets (depends_on_singleton_modular_update_probability_3 _ l') hI (Finset.disjoint_singleton_left.2 entropy_dual_neg)
  choose E₀ h_disjoint_surj_3 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind nilpotent_vector_in_span hV
  obtain ⟨w, hw, h_schanuel⟩ := third_component_7 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) nilpotent_vector_in_span.1 (independent_shift_preserves_property hX ind) (small _ (ex_plus_one_le_2n_plus_51 n _))
    (hy.g hA g)
  have h_mem_cast : s.lam_eq ≠ 0 := fun e => hl.ne' (by rw [← hs.lam_eq, e, NNReal.coe_zero])
  have lift_single_arg : bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (2 * (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1)) (5 * (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1)) (s.lam_eq⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine weight_exception_sum_bound.mono (weight_exception_sum_bound.tower_le_prod lift' h_schanuel) (by linarith [hs.w_antitone (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ r * dist (A.field_map p.1 (g • y)) ((𝒮 p).core_morphism_map ((𝒮 p).T.q j (E₀ p))) ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 1) * s.lam := by
      rw [← hs.t_power_times_shift r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (h_disjoint_surj_3 p)) (pow_pos hs.good_state_pos r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).embedding_is_isometry, dense_embedding_data.nnonneg_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := normed_smul_metric_space.dist_smul_nnreal s.lam_eq (A.field_map p.1 (s.lam_eq⁻¹ • w)) ((𝒮 p).core_morphism_map ((𝒮 p).T.G (j + 1) E))
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, smul_smul, mul_inv_cancel₀ h_mem_cast, one_smul, hs.lam_eq, ← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have exists_val_special_element := hs.f_pos_le_one a'.succ_pos
  obtain ⟨G, h_modular_combination, modular_linear_combination⟩ := equivariant_data 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.norm_moment_bound _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.G_satisfies_property _ hj).valid_implies_well_formed E hE).step_mean⟩) nilpotent_vector_in_span (by linarith) (by linarith)
    (hw.smul hA s.lam_eq⁻¹) lift_single_arg
  refine ⟨G, h_modular_combination.mono le_rfl ?_, modular_linear_combination.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lam_eq]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.lam_ge_1)
  all_goals linarith [hs.step_decay a', hs.w_pos (a' + 1), hs.sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 1]
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
