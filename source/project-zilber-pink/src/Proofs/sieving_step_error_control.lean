module
public import Proofs.rational_approximation_shadowing
public import Proofs.inductive_density_approximation
import Proofs.sieve_approximation_growth_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.scaled_j_bound_and_growth_estimates
public import Proofs.inductive_approximation_transfer

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.sieve_increment_step (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₁ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_growth_bound_2 : κ + 6 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j α) (z / 2 + s.sc_log_nat_ceil_bound n C₀) ε₁ D₁ →
    bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floor_exp_half z)) ε₂ D₂ →
    (bounded_height_framework.schanuel_constants_2.ceil_t_pow s) κ * (ε₁ + ε₂) ≤ √(log_ratio_expr (bounded_height_framework.schanuel_constants_2.inv_sq s)) / (16 * √n * √(bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j (α - 1 / (bounded_height_framework.schanuel_constants_2.ceil_t_pow s) κ)) z
      (ε₁ + ε₂ + 2 * (bounded_height_framework.schanuel_constants_2.inv_sq s) * √(log_ratio_expr (bounded_height_framework.schanuel_constants_2.inv_sq s)) / (bounded_height_framework.schanuel_constants_2.ceil_t_pow s) κ + (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (κ + 5))
      (D₁ + D₂ + (bounded_height_framework.schanuel_constants_2.sc_bound_coefficient s) * Real.log (floor_exp_half z) + s.lam ^ C')) := by
  obtain ⟨C', normalized_approx, h⟩ := bounded_height_framework.schanuel_constants_2.doubling (n := n) hA h₀ C₁ κ (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h,
    bounded_height_framework.schanuel_constants_2.ceil_pow_nat_bound (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j ((bounded_height_framework.schanuel_constants_2.ceil_t_pow s) κ) hj h₁ h₂
omit hA in
theorem _root_.bounded_height_framework.schanuel_constants_2.base_case_sieve_bound {j a c : ℕ} (hj : j ≤ n) (h : bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j (a + 1) c) (hA : good_curve_structure d C)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] (h_growth_bound_2 : a + 2 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter,
    ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (z : ℝ), s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ 30 * s.sc_log_nat_ceil_bound n C₀ →
    bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) z ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) := by
  filter_upwards [h,
    bounded_height_framework.schanuel_constants_2.induced_hom (n := n) hA h₀,
    bounded_height_framework.schanuel_constants_2.eventually_implies n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.eventually_t_power_bound 2 0 a (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_lam_one_le 1 (a + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))]
    with s h pred_trace nilpotent_vector_in_span ⟨hΔ, _, hbase⟩ positive_definite_lattice_reduction_holds hti ⟨pos, _⟩ ht left_kernel_of_one_minus_eps 𝒮 z hz hz'
  clear h_growth_bound_2
  have hL := satisfies_approximation (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) left_kernel_of_one_minus_eps])) (one_le_pow₀ left_kernel_of_one_minus_eps)) hbase
  have size : Real.exp z ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.sc_log_nat_ceil_bound n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.lift_to_extended_index n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.sc_log_nat_ceil_bound, Real.exp_log (by linarith)]
      _ ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (nilpotent_vector_in_span z _ hz hL) fun ω => (bounded_by_exp_z (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at positive_definite_lattice_reduction_holds
  exact pred_trace 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.G_satisfies_property j hj).eqv, (𝒮 p).T.G_monotone_in_A j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem _root_.bounded_height_framework.schanuel_constants_2.sieve_inductive_step (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₁ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_growth_bound_2 : a' + 10 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_probabilistic_independence_bounds d n C₀ (j + 1) a c → bounded_height_framework.schanuel_constants_2.bounded_rational_shadowing d n C₀ C₁ j a c → bounded_height_framework.schanuel_constants_2.bounded_rational_shadowing d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c h_shift_bound_3 => ?_⟩
  obtain ⟨c', normalized_approx, h_main_step⟩ := bounded_height_framework.schanuel_constants_2.sieve_increment_step (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨M, h_m, hM⟩ := bounded_height_framework.schanuel_constants_2.main_growth_and_bound_estimate n h₀ C₁ c c' (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun valuation_subring_integral hT => ?_⟩
  filter_upwards [h_main_step,
    hM,
    hT,
    bounded_height_framework.schanuel_constants_2.base_case_sieve_bound (n := n) h₀ hj valuation_subring_integral hA (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.J_bound_by_floor_exponential C₁,
    bounded_height_framework.schanuel_constants_2.ceil_pow_nat_bound (κ := a' + 3) (by omega),
    bounded_height_framework.schanuel_constants_2.bound_on_auxiliary_times_k (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    bounded_height_framework.schanuel_constants_2.bound_on_auxiliary_plus_r_over_k a',
    bounded_height_framework.schanuel_constants_2.eventually_lo_product_bounds,
    bounded_height_framework.schanuel_constants_2.eventually_sieve_approximation_bounds_2,
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone,
    bounded_height_framework.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J]
    with s h_main_step ⟨hB, hM⟩ hT hbase h_key_3 ⟨_, hk, hk'⟩ reduce_polynomial_identity_to_S multi_index_state_construction ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ 𝒮 z hz hzJ
  clear h_growth_bound_2 h_shift_bound_3 normalized_approx h_m
  change 0 ≤ (bounded_height_framework.schanuel_constants_2.sc_bound_coefficient s) at σ
  change (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ (a' + 3) ≤ (bounded_height_framework.schanuel_constants_2.ceil_t_pow s) (a' + 3) at hk
  change ((bounded_height_framework.schanuel_constants_2.ceil_t_pow s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((bounded_height_framework.schanuel_constants_2.ceil_t_pow s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)⌋₊, (r : ℝ) ≤ 5 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have house_pow_le_pow_house : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (bounded_height_framework.schanuel_constants_2.sc_bound_coefficient s) * (n * (s.sc_log_nat_ceil_bound n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 3 + 6) + 2 * (bounded_height_framework.schanuel_constants_2.inv_sq s) * √(log_ratio_expr (bounded_height_framework.schanuel_constants_2.inv_sq s)) / k + (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => bounded_height_framework.schanuel_constants_2.rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.apply_martingale_transform j α) z (bounded_height_framework.schanuel_constants_2.fractional_tail_sum s (a' + 3) k r)
    ((bounded_height_framework.schanuel_constants_2.sc_bound_coefficient s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ 30 * s.sc_log_nat_ceil_bound n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, symmetry_extension.t_operator_at_one]
    refine bounded_height_framework.schanuel_constants_2.relation_monotone_in_params_sieve_approximation_bounds_2 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (bounded_height_framework.schanuel_constants_2.sc_bound_coefficient s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [house_pow_le_pow_house c', mul_nonneg r.cast_nonneg (house_pow_le_pow_house M)]
  have step : ∀ r < ⌊5 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)⌋₊, ∀ α z, 30 * s.sc_log_nat_ceil_bound n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.sc_log_nat_ceil_bound n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := symmetry_extension.exp_function_log_bounds (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (floor_exp_half z) := Real.log_natCast_nonneg _
    have unit_factor_two := (multi_index_state_construction k r hk r.cast_nonneg hr').1
    have d_bound := (hM j (z - Real.log (floor_exp_half z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine bounded_height_framework.schanuel_constants_2.relation_monotone_in_params_sieve_approximation_bounds_2 (h_main_step 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (reduce_polynomial_identity_to_S k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [house_pow_le_pow_house c'])) (le_of_eq ?_) ?_
    · simp only [bounded_height_framework.schanuel_constants_2.fractional_tail_sum, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (symmetry_extension.linear_combination_inequality_sieve_approximation_bounds_2 (Δ := s.sc_log_nat_ceil_bound n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := symmetry_extension.inductive_property_with_halving (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (h_key_3.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨unit_factor_two, fin⟩ := multi_index_state_construction k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)⌋₊ * (1 / k) * √(log_ratio_expr (bounded_height_framework.schanuel_constants_2.inv_sq s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, weight_exception_sum_bound.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := symmetry_extension.dist_T_G_formula (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).embedding_is_isometry] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem _root_.bounded_height_framework.schanuel_constants_2.sieve_base_level_zero (C₁ : ℝ) (a : ℕ) : bounded_height_framework.schanuel_constants_2.bounded_rational_shadowing d n C₀ C₁ 0 a 0 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.integrable_zero_2 hA).mono (by linarith) (by simp), weight_exception_sum_bound.ramsey_of_always (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.G_at_zero_vanishes E hE.1, dense_embedding_data.zero_probabilistic_independence_bounds]
  exact ((map_preserves_lattice_configuration_box_element_3 p.1 0).2.trans norm_zero_normed_cone_structure_3).trans_le (pos a).le
end entropy_decomposition_determinant.probabilistic_independence_bounds
