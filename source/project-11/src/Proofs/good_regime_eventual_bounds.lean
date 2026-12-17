import Proofs.rational_approximation_shadow
import Proofs.good_regime_bounds
import Proofs.submodule_vanishing_filter
import Proofs.schanuel_growth_parameters
import Proofs.good_state_regime_bounds
import Proofs.rational_approximation_lift_2
import Proofs.good_regime_bounds_2

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
namespace good_state_structure
variable {s : Sc} (h : bounded_height_framework.schanuel_constants_2.good_state_structure s)
include h
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.s_eq_lam : (s.s_eq_lam : ℝ) = s.lam := Real.coe_toNNReal _ h.sieve_lambda_positive.le
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.bounds_good_regime_parameter_bounds_3 : 0 < (bounded_height_framework.schanuel_constants_2.inv_sq s) ∧ (bounded_height_framework.schanuel_constants_2.inv_sq s) ≤ 1 := ⟨h.scaled_lambda_positive 2, h.scaled_lambda_antitone (Nat.zero_le 2)⟩
theorem _root_.bounded_height_framework.schanuel_constants_2.good_state_structure.le_eta : eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s) ≤ (bounded_height_framework.schanuel_constants_2.inv_sq s) := by
  obtain ⟨h₀, h₁⟩ := h.bounds_good_regime_parameter_bounds_3
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end good_state_structure
def _root_.bounded_height_framework.schanuel_constants_2.size_constraints (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_condition (n : ℕ) (h₀ : 10 ≤ C₀)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ k l, 1 ≤ k →
    parameter_size_constraints_complexity_degree_bounds s n C₀ (zmod_to_int_lift (single_entry_row (s.S_bound n C₀ k) l)) := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.sieve_condition_implies_property n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.opaque_base_ge_one_eventually n (C₀ := C₀) (by omega)] with s h_good_regime hb k l hk
  refine h_good_regime _ _ (le_trans ?_ (weight_function_monotone_in_k hb hk)) (construction_satisfies_property_good_regime_eventual_bounds (s.sc_lower_bound_sc_parameter_definitions n C₀ k) l)
  simp [Sc.S_bound]
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_gap_bound_good_regime_eventual_bounds_2 (n : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
    (T : tower_data_probabilistic_independence_bounds W n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)), ∀ j ≤ n, ∀ E, uniform_random_variable E → norm_from_origin (T.G j E) ≤ 1 := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    bounded_height_framework.schanuel_constants_2.t_power_times_seq_decay n 0 0 (bounded_height_framework.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_2 _), (T.norm_moment_bound j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s) ≤ j * (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) 2 := mul_le_mul_of_nonneg_left hs.le_eta (Nat.cast_nonneg _)
    _ ≤ n * (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) 1 := mul_le_mul hj' (hs.scaled_lambda_antitone one_le_two) (hs.scaled_lambda_positive _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a] using hn
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_step (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 3 * c + 10 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ {q : ℕ} [NeZero q] (W : product_finite_type → ZMod q) (u : A.M.F) (R D : ℝ),
    uniform_random_variable W → bounded_height_framework.schanuel_constants_2.size_constraints s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 + 1) (D + s.lam ^ C') ∧ norm_from_origin v ≤ norm_from_origin u + s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) / 20 + 2 ∧
      almost_every_def (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => dist (A.res_functorial_map p.1 v) (A.res_functorial_map p.1 u ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, normalized_approx, hF⟩ := bounded_height_framework.schanuel_constants_2.rational_approx_local_system hA 1 (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  obtain ⟨C₂, h_m, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.sum_rational_approximation hA h₀ (c + 2) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    hF,
    height_product_bound_height_invariance_and_dependence,
    bounded_height_framework.schanuel_constants_2.J_dominates_poly_in_lam 1 (C₁ + 1) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))] with s hs hF height_product_bound_height_invariance_and_dependence left_kernel_of_one_minus_eps q _ W u R D hW hq hu hR hD
  clear h_shift_bound normalized_approx h_m
  have hH : 400 * H W ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_f_exists_2, h_eventually_nonzero⟩ := hF W hW.1 (by linarith [entropy_nonnegativity_finite_probability_entropy W])
  have h_log_f := h_f_exists_2.smul hA s.s_eq_lam
  rw [hs.s_eq_lam, ← pow_succ'] at h_log_f
  have hl := hs.sieve_lambda_positive
  have ht := hs.good_state_pos
  obtain ⟨v, boolean_component_weight, of_target, red⟩ := height_product_bound_height_invariance_and_dependence u _ _ _ _ _ hu h_log_f (hR.trans (hs.two_pow_q_le_C (by omega)))
    (by linarith [hs.lam_t_sq_bound, hs.two_pow_q_le_C (show 2 ≤ c + 2 by omega), show 0 < s.lam * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 2 by positivity])
    (hD.trans (hs.J_le_J_cubed_good_regime_parameter_bounds_3)) (by linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_3])
  refine ⟨v, boolean_component_weight.mono le_rfl ?_, ?_, red.mono (hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (by omega)) fun p hp => ?_⟩
  · linarith [hs.nat_sum_power_bound (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_remaining : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W) ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [gaussian_variance_eq_entropy hW.1]; linarith) (by positivity) |>.2
    have h_norm_bound_4 : norm_from_origin (s.s_eq_lam • F) ≤ s.lam * ((bounded_height_framework.schanuel_constants_2.scale_param s) / 20 + s.sc_inv_lam_pow_c 1) := by
      rw [norm_smul_normed_cone_structure, hs.s_eq_lam]
      gcongr
      linarith [norm_triangle_inequality_metric_norm_inequalities F (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W)]
    linarith [norm_triangle_inequality_metric_norm_inequalities v (u ⊞₂ s.s_eq_lam • F), norm_subadditive_sieve_projection_bounds u (s.s_eq_lam • F), hs.g_le_one (c + 2), hs.lam_times_g_one_eq_one]
  · have h_main_bound_2 : dist (A.res_functorial_map p.1 (s.s_eq_lam • F)) (s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W) ≤ 1 := by
      rw [adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hs.s_eq_lam, ← projection_of_limit_equals_limit_of_restriction p.1 hW.1, ← hs.lam_times_g_one_eq_one]
      gcongr
      exact (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans h_eventually_nonzero
    have := shift_isometry (A.res_functorial_map p.1 u) (A.res_functorial_map p.1 (s.s_eq_lam • F)) (A.res_functorial_map p.1 u) (s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.res_functorial_map p.1 v) (A.res_functorial_map p.1 u ⊞₂ A.res_functorial_map p.1 (s.s_eq_lam • F))
      (A.res_functorial_map p.1 u ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W), hs.g_le_one (c + 2)]
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
