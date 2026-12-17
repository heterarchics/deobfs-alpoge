module
public import Proofs.rational_approximation_regime
public import Proofs.inductive_density_approximation
import Proofs.submodule_coloring_predicate

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem scaled_cardinality {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, paired_relation_structure d n C₀ j a c → level_4_approximation_property d n C₀ j a' C' := by
  obtain ⟨r, b, hloc⟩ := existence_of_approximation_params n h₀ (a' + 1)
  refine ⟨b + a' + 3 + r, fun c => ?_⟩
  obtain ⟨C₁, third_component_5⟩ := eventually_inductive_step_good_regime_eventual_bounds_3 (n := n) hA h₀ r 3 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [eventually_property_good_regime_eventual_bounds_5, h, third_component_5, bridge_backward_map (n := n) hA h₀ 4, hloc, inductive_step_density n h₀, eventually_for_large_C0 n h₀,
    times_lam_ge_one (b + a' + 3), times_lam_ge_one (b + 1), dominates_probabilistic_independence_bounds 3 (a' + 1), J_dominates_const_times_lam_pow 1 C₁]
    with s hs h third_component_5 hcop hloc hper small one one' sc_inv_lam_pow_c left_kernel_of_one_minus_eps 𝒮
  set q := s.S_bound n C₀ (ex n j + 1)
  set q' := s.S_bound n C₀ (ex n (j + 1) + 1)
  set e := s.sc_inv_t_pow_a (b + a' + 3)
  have hl := hs.lam_is_positive
  obtain ⟨l, y, hy, density_zero_filter⟩ := h 𝒮
  obtain ⟨yo, hyo⟩ := axiom_of_choice_for_approximate_existence density_zero_filter
  obtain ⟨l', hl'⟩ := exists_not_in_range_good_regime_eventual_bounds_3 q' (index_split q l)
  obtain ⟨B, hBX, h_sl3_instance⟩ := box_existence_from_inequality (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ _) hl'
  have hu : uniform_random_variable (shifted_pair (crt_push_filter q l) (crt_push_filter q' l')) :=
    hBX ▸ h_sl3_instance ▸ B.unit_interval_measure (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ _)
  obtain ⟨hX, hX', hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have hW : uniform_random_variable (shift_label (crt_push_filter q l) (lift_vec_to_O (crt_push_filter q' l'))) :=
    independent_shift_preserves_property hX (hi.mono (fun _ _ e => e) fun _ _ e => by simp only [lift_vec_to_O, e])
  obtain ⟨w, hw, Z_satisfies_relation⟩ := third_component_5 𝒮 (crt_push_filter q' l') (shift_label (crt_push_filter q l) (lift_vec_to_O (crt_push_filter q' l'))) y
    (fun p => yo p (crt_push_filter q l)) hX'.1 hW (small _ (dominates_ex_le n j)) hy
  have hcop := hcop 𝒮 w _ _ (fun p => preserves_truncation (crt_push_filter q' l') (s.density_x r • yo p (crt_push_filter q l) ⊞₂
    s.lam_eq • kernel_quotient_path_construction (𝒮 p).W (shift_label (crt_push_filter q l) (lift_vec_to_O (crt_push_filter q' l')))))
    hw le_rfl (by linarith [hs.J_le_two_J_squared_good_regime_parameter_bounds_3])
  refine ⟨l', w, hw, ((hyo.and_complexity Z_satisfies_relation).and_complexity hcop).mono ?_ fun p hp => ?_⟩
  · linarith [hs.antitone_good_regime_parameter_bounds_2 (show a' + 1 ≤ b + a' + 3 + r by omega), hs.step_decay a', hs.scaled_lambda_positive (a' + 1),
      hs.antitone_good_regime_parameter_bounds_3 (show 1 ≤ 4 by omega)]
  obtain ⟨⟨⟨h_approx_cond_14, h_periodic, vanishing_on_invertible_R_matrices⟩, downward_map⟩, hpr⟩ := hp
  have tr : s.t ^ r * dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo p (crt_push_filter q l))) ≤ e * s.lam := by
    refine (mul_le_mul_of_nonneg_left vanishing_on_invertible_R_matrices (pow_nonneg hs.good_regime_t_positive.le r)).trans_eq ?_
    rw [← mul_assoc, hs.t_power_times_shift]
  have idempotent_commutes_with_a := mul_le_mul_of_nonneg_right (hs.antitone_good_regime_parameter_bounds_2 (show b ≤ b + a' + 3 + r by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.antitone_good_regime_parameter_bounds_2 (show b + 1 ≤ b + a' + 3 + r by omega)) hl.le
  have matrix_dim := mul_le_mul_of_nonneg_right (hs.step_decay b) hl.le
  have eb' := mul_le_mul_of_nonneg_right (hs.strict_decay_good_regime_parameter_bounds_3 (show b < b + a' + 3 by omega)) hl.le
  have e_map_i_idempotent := mul_le_mul_of_nonneg_right (hs.strict_decay_good_regime_parameter_bounds_3 (show a' + 1 < b + a' + 3 by omega)) hl.le
  have finset_product_norm_ratio := mul_le_mul_of_nonneg_right (hs.step_decay a') hl.le
  have symplectic_action_implies_matrix_en := hs.bounded_by_one_good_regime_parameter_bounds_3 4
  obtain ⟨yh, mid, hd⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) (crt_push_filter q l) (crt_push_filter q' l')
    (h_approx_cond_14.mono idempotent_commutes_with_a)
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ h_approx_cond_14 h_periodic).mono (by linarith)) hu (by linarith)
  refine ⟨yh, mid.mono (by linarith), fun E hE => ?_⟩
  have := dist_triangle (A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation (crt_push_filter q' l') (s.density_x r • yo p (crt_push_filter q l) ⊞₂
    s.lam_eq • kernel_quotient_path_construction (𝒮 p).W (shift_label (crt_push_filter q l) (lift_vec_to_O (crt_push_filter q' l')))))) ((𝒮 p).core_morphism_map (yh E))
  rw [(𝒮 p).embedding_is_isometry] at this
  linarith [hd E hE]

theorem fourier_inversion {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, level_4_approximation_property d n C₀ j a c → eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c → four_distinct_indices d n C₀ j a' C' := by
  obtain ⟨b, h4⟩ := dense_box_approximation_refined n h₀ (a' + 1)
  refine ⟨b + a' + 3, fun c => ?_⟩
  obtain ⟨C₁, height_product_bound_height_invariance_and_dependence⟩ := binary_sum_rational_existence hA h₀ 5
  obtain ⟨C₂, h_intro_33⟩ := eventually_rational_approximation_good_regime_eventual_bounds (n := n) hA h₀ 5 (c + C₁ + 2) (by norm_num)
  refine ⟨C₂, fun h3 group_action_jet_smoothness => ?_⟩
  filter_upwards [eventually_property_good_regime_eventual_bounds_5, h3, group_action_jet_smoothness, height_product_bound_height_invariance_and_dependence, h_intro_33, h4, eventually_for_large_C0 n h₀,
    eventually_exists_E n h₀, eventually_satisfies_good_regime_eventual_bounds n h₀,
    eventually_bounded n (C₀ := C₀) (by omega), times_lam_ge_one (b + a' + 3), dominates_probabilistic_independence_bounds 2 (a' + 1), J_dominates_const_times_lam_pow 1 (c + 1)]
    with s hs h3 group_action_jet_smoothness height_product_bound_height_invariance_and_dependence h_intro_33 h4 small hat h_good_regime hb one sc_inv_lam_pow_c left_kernel_of_one_minus_eps 𝒮
  set q' := s.S_bound n C₀ (ex n (j + 1) + 1)
  set a := b + a' + 3
  have hl := hs.lam_is_positive
  obtain ⟨l, y, hy, density_zero_filter⟩ := h3 𝒮
  obtain ⟨l₂, hl₂⟩ := exists_not_in_range_good_regime_eventual_bounds_3 (s.S_bound n C₀ 1) (index_split q' l)
  obtain ⟨B, rfl, rfl⟩ := box_existence_from_inequality (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ 1) hl₂
  obtain ⟨G, hG, has_deriv_g⟩ := group_action_jet_smoothness 𝒮 (lift_vec_to_O B.Y) (h_good_regime 1 B.box_nat le_rfl) fun ω =>
    (zmod_lift_abs_le_q B.Y ω).trans (by exact_mod_cast counting_function_monotone_in_k hb (ex_at_least_one n j))
  have rat_smul_apply := hG.smul hA s.lam_eq
  rw [hs.lam_eq] at rat_smul_apply
  have h₁ : s.lam * (100 * s.t) ≤ s.lam * s.t ^ 2 := mul_le_mul_of_nonneg_left hs.good_regime_t_squared_bound hl.le
  have h₂ : 100 * s.lam ≤ s.lam * s.lam := mul_le_mul_of_nonneg_right hs.lambda_at_least_100 hl.le
  have hc : s.lam ^ c ≤ s.lam ^ (c + 1) := hs.two_pow_q_leq_C c.le_succ
  obtain ⟨shifted_argument, hzt, -, h_height_bound⟩ := height_product_bound_height_invariance_and_dependence y (s.lam_eq • G) _ _ _ _ hy rat_smul_apply (hs.two_pow_q_leq_C (by norm_num))
    (by linarith [hs.lam_t_sq_bound, hs.two_pow_q_leq_C (show 2 ≤ 5 by norm_num)]) (by linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_4])
    (by rw [← pow_succ']; linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_4])
  have hQ : weight_exception_sum_bound (s.sc_inv_t_pow_a a) fun p => ∃ z : {z : (𝒮 p).W.M.F // stabilizer_of_coloring (shifted_pair B.X B.Y) z},
      (∃ yh : (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F,
        (∀ E, zmod_equidistribution_main s E (lift_vec_to_O B.X) → dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yh E)) ≤ s.sc_inv_t_pow_a a * s.lam) ∧
        ∀ E₁ E₂, zmod_equidistribution_main s E₁ (lift_vec_to_O B.X) → zmod_equidistribution_main s E₂ (lift_vec_to_O B.Y) →
          dist z.1 (yh E₁ ⊞₂ s.lam_eq • (𝒮 p).T.G j E₂) ≤ 4 * (s.sc_inv_t_pow_a a * s.lam) + 1) ∧
      (s.sc_inv_t_pow_a a * s.lam ≤ s.sc_inv_t_pow_a b * s.lam → norm_from_origin (proj_onto_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B z.1)) ≤ s.sc_inv_t_pow_a b * s.lam →
        norm_from_origin (proj_onto_set (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B z.1))) ≤ s.sc_inv_t_pow_a b * s.lam →
        ∀ E, zmod_equidistribution_main s E (lift_vec_to_O B.Box_g6_eval) → dist (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B z.1)) ((𝒮 p).T.q j E) ≤
          s.sc_inv_t_pow_a (a' + 1) * s.lam) :=
    density_zero_filter.mono le_rfl fun p ⟨yh, mid, Z_satisfies_relation⟩ => by
      obtain ⟨z, cubic_polynomial_log_height_main_inequality, nz, fin⟩ := h4 p (𝒮 p).W (𝒮 p).T j hj B _ yh mid
      exact ⟨⟨z, cubic_polynomial_log_height_main_inequality⟩, ⟨yh, Z_satisfies_relation, nz⟩, fin⟩
  have : ∀ p : divisibility_constraints_full C₀ s.J, Nonempty {z : (𝒮 p).W.M.F // stabilizer_of_coloring (shifted_pair B.X B.Y) z} :=
    fun _ => ⟨⟨0, holds_for_zero_good_regime_eventual_bounds _⟩⟩
  obtain ⟨cross_block_apply, h_cross_block⟩ := axiom_of_choice_for_approximate_existence hQ
  have ht : s.lam ^ c + s.lam * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    rw [← pow_succ']
    linarith [hs.lambda_power_antitone (show c < c + C₁ + 2 by omega),
      hs.lambda_power_antitone (show c + 1 < c + C₁ + 2 by omega),
      hs.lambda_power_antitone (show C₁ < c + C₁ + 2 by omega), hs.lam_pow_at_least_one (c + C₁ + 2)]
  have hR : 4 * (s.lam ^ 4 + s.lam * (s.t + 1) + 1) ≤ s.lam ^ 5 := by
    linarith [hs.lambda_power_antitone (show 4 < 5 by omega), hs.two_pow_q_leq_C (show 2 ≤ 4 by omega), hs.lam_pow_at_least_one 4,
      hs.lam_t_sq_bound, h₁, h₂]
  obtain ⟨w, hw, -, -, h_schanuel⟩ := h_intro_33 𝒮 B shifted_argument _ (fun p => (cross_block_apply p).1)
    (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ 1)
    (small _ (dominates_ex_le n (j + 1))) (small 1 (by omega)) (hzt.mono le_rfl ht) hR fun p => (cross_block_apply p).2
  refine ⟨B.box_dim, w, hw, (((h_cross_block.and_complexity has_deriv_g).and_complexity h_height_bound).and_complexity h_schanuel).mono ?_ fun p hp E hE => ?_⟩
  · linarith [hs.strict_decay_good_regime_parameter_bounds_3 (show a' + 1 < a by omega), hs.step_decay a',
      hs.scaled_lambda_positive a, hs.antitone_good_regime_parameter_bounds_3 (show 1 ≤ 5 by omega)]
  obtain ⟨⟨⟨⟨⟨yh, h_recursion_snd, nz⟩, fin⟩, point_map_eval⟩, h_z_pow_eq⟩, w₁, w₂, w₃⟩ := hp
  obtain ⟨E₁, h_approx_condition⟩ := hat (ex n (j + 1) + 1) B.box_dim (by omega) p
  obtain ⟨E₂, h_prob_indep_bound_5⟩ := hat 1 B.box_nat le_rfl p
  rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul] at h_z_pow_eq
  have d₁ := op_lipschitz (A.field_map p.1 y) (s.lam_eq • A.field_map p.1 G) ((𝒮 p).core_morphism_map (yh E₁))
    (s.lam_eq • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E₂))
  rw [normed_smul_metric_space.dist_smul_nnreal, hs.lam_eq] at d₁
  have d₂ := nz E₁ E₂ h_approx_condition h_prob_indep_bound_5
  rw [← (𝒮 p).embedding_is_isometry, dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dist_comm] at d₂
  have d₃ := dist_triangle4 (A.field_map p.1 shifted_argument) (A.field_map p.1 y ⊞₂ s.lam_eq • A.field_map p.1 G)
    ((𝒮 p).core_morphism_map (yh E₁) ⊞₂ s.lam_eq • (𝒮 p).core_morphism_map ((𝒮 p).T.G j E₂)) ((𝒮 p).core_morphism_map (cross_block_apply p).1)
  have hD := mul_le_mul_of_nonneg_left (point_map_eval E₂ h_prob_indep_bound_5) hl.le
  have idempotent_commutes_with_a := mul_le_mul_of_nonneg_right (hs.strict_decay_good_regime_parameter_bounds_3 (show b < a by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.strict_decay_good_regime_parameter_bounds_3 (show a' + 1 < a by omega)) hl.le
  have e₀ : 3 * dist (A.field_map p.1 shifted_argument) ((𝒮 p).core_morphism_map (cross_block_apply p).1) + 20 ≤ 44 * (s.sc_inv_t_pow_a a * s.lam) := by
    linarith [h_recursion_snd E₁ h_approx_condition, hs.bounded_by_one_good_regime_parameter_bounds_3 5]
  have scale_integer_matrix := fin (mul_le_mul_of_nonneg_right (hs.antitone_good_regime_parameter_bounds_2 (show b ≤ a by omega)) hl.le)
    (w₂.trans (by linarith))
    (w₃.trans (by linarith)) _ (hE.loc_action (locality_preserved_under_transform (shift_preserves_property_good_regime_eventual_bounds (s.sc_field_size_at_least_two n C₀ _) B.box_dim).1) (B.g 6))
  rw [← ((𝒮 p).T.h_eqv_measurable j hj).eqv (B.g 6) E hE.1, ← (𝒮 p).embedding_is_isometry, dense_embedding_data.group_smul_x] at scale_integer_matrix
  rw [← _root_.dist_smul (B.g 6)]
  linarith [dist_triangle (B.g 6 • A.field_map p.1 w)
    ((𝒮 p).core_morphism_map (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B (cross_block_apply p).1)))
    (B.g 6 • (𝒮 p).core_morphism_map ((𝒮 p).T.q j E)), mul_le_mul_of_nonneg_right (hs.step_decay a') hl.le]

theorem existence_of_good_E {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, four_distinct_indices d n C₀ j a c → eventually_rational_approximation_probabilistic_independence_bounds d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := distance_bound_via_E0 n h₀ (a' + 1)
  refine ⟨a' + 2 + r, fun c => ?_⟩
  obtain ⟨C₁, third_component_5⟩ := eventually_inductive_step_good_regime_eventual_bounds_3 (n := n) hA h₀ r 5 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [eventually_property_good_regime_eventual_bounds_5, h, third_component_5, hloc, rational_approximation_step_probabilistic_independence_bounds_5 (n := n) hA h₀ 1, eventually_bound_on_G n, eventually_for_large_C0 n h₀,
    dominates_probabilistic_independence_bounds 6 (a' + 1)] with s hs h third_component_5 hloc equivariant_data hG small sc_inv_lam_pow_c 𝒮 V h_good_regime hV
  set q' := s.S_bound n C₀ (ex n (j + 1) + 1)
  have hl := hs.lam_is_positive
  have hj' : j + 1 ≤ n := hj
  obtain ⟨l, y, hy, hlift⟩ := h 𝒮
  obtain ⟨I, hI⟩ := h_good_regime.1
  obtain ⟨g, l', hl', hg⟩ := exists_transformed_element_outside_finset q' l I
  have hX := shift_preserves_property_good_regime_eventual_bounds (s.sc_field_size_at_least_two n C₀ (ex n (j + 1) + 1)) l'
  have hi : Indep (crt_push_filter q' l') V :=
    indep_of_disjoint_index_sets (depends_on_singleton_modular_update_probability_3 q' l') hI (Finset.disjoint_singleton_left.2 hl')
  have hlift' := hlift.g (fun p => ((𝒮 p).T.h_eqv_measurable j hj).eqv)
    (locality_preserved_under_transform (shift_preserves_property_good_regime_eventual_bounds (s.sc_field_size_at_least_two n C₀ _) l).1) g
  have hV' : loc_action g (lift_vec_to_O (crt_push_filter q' l)) = lift_vec_to_O (crt_push_filter q' l') := by rw [← hg]; rfl
  rw [hV'] at hlift'
  choose E₀ h_disjoint_surj_4 hd using fun p : divisibility_constraints_full C₀ s.J =>
    hloc p (𝒮 p).W (𝒮 p).T j hj (crt_push_filter q' l') V hX hi h_good_regime hV
  obtain ⟨w, hw, Z_satisfies_relation⟩ := third_component_5 𝒮 V (shift_label (crt_push_filter q' l') V) (g • y)
    (fun p => (𝒮 p).T.q j (E₀ p)) h_good_regime.1
    (independent_shift_preserves_property hX hi) (small _ (dominates_ex_le n (j + 1))) (hy.g hA g)
  set k := (s.lam⁻¹).toNNReal
  have hk : (k : ℝ) = s.lam⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hl.le)
  have exists_compatible_beta : k * s.lam_eq = 1 := NNReal.eq
    (by rw [NNReal.coe_mul, hk, hs.lam_eq, NNReal.coe_one, inv_mul_cancel₀ hl.ne'])
  have lift : sc_approximation_monotonicity 𝒮 (s.sc_inv_t_pow_a (a' + 2 + r) + 2 * s.sc_inv_lam_pow_c 1)
      (s.sc_inv_t_pow_a (a' + 2) + 3 * s.sc_inv_lam_pow_c 1 + s.sc_inv_t_pow_a (a' + 1)) (k • w)
      (fun p => (𝒮 p).T.G (j + 1)) V := (hlift'.and_complexity Z_satisfies_relation).mono le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have e₁ : (𝒮 p).core_morphism_map ((𝒮 p).T.G (j + 1) E) = k • (𝒮 p).core_morphism_map (s.lam_eq • (𝒮 p).T.G (j + 1) E) := by
      rw [dense_embedding_data.nnonneg_smul, smul_smul, exists_compatible_beta, one_smul]
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, e₁, normed_smul_metric_space.dist_smul_nnreal, hk, inv_mul_le_iff₀ hl]
    have tr : s.t ^ r * dist (A.field_map p.1 (g • y)) ((𝒮 p).core_morphism_map ((𝒮 p).T.q j (E₀ p))) ≤
        s.sc_inv_t_pow_a (a' + 2) * s.lam := by
      refine (mul_le_mul_of_nonneg_left (h₁ _ (h_disjoint_surj_4 p)) (pow_nonneg hs.good_regime_t_positive.le r)).trans_eq ?_
      rw [← mul_assoc, hs.t_power_times_shift]
    have h₃ := hd p E hE
    rw [← (𝒮 p).embedding_is_isometry] at h₃
    linarith [dist_triangle (A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation V (s.density_x r • (𝒮 p).T.q j (E₀ p) ⊞₂
      s.lam_eq • kernel_quotient_path_construction (𝒮 p).W (shift_label (crt_push_filter q' l') V))))
      ((𝒮 p).core_morphism_map (s.lam_eq • (𝒮 p).T.G (j + 1) E)), hs.lambda_times_one_eq_one]
  have e₂ := hs.antitone_good_regime_parameter_bounds_2 (show a' + 1 ≤ a' + 2 by omega)
  have e₃ := hs.antitone_good_regime_parameter_bounds_2 (show a' + 1 ≤ a' + 2 + r by omega)
  have e₄ := hs.positive_index_bound (show 0 < a' + 1 by omega)
  have e₅ := hs.step_decay a'
  have t₁ := hs.sc_inv_lam_pow_positive_good_regime_parameter_bounds_2 1
  obtain ⟨y', hy', hl'⟩ := equivariant_data 𝒮 _ _ _ _ (k • w) _ V
    (fun p E hE => ⟨((𝒮 p).T.norm_moment_bound (j + 1) hj' E hE).2,
    hG (𝒮 p).T (j + 1) hj' E hE, (((𝒮 p).T.G_satisfies_property (j + 1) hj').apply_satisfies E hE).step_mean⟩) h_good_regime (by linarith)
    (by linarith) (hw.smul hA k) lift
  refine ⟨y', hy'.mono le_rfl ?_, hl'.mono (by linarith) (by linarith)⟩
  rw [hk]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hs.one_le_of_nonzero_T)

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation
