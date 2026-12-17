module
public import Proofs.rational_approximation_shadow
public import Proofs.good_regime_bounds
import Proofs.submodule_vanishing_filter
public import Proofs.schanuel_growth_parameters
public import Proofs.good_state_parameter_bounds
public import Proofs.rational_lift_approximation
public import Proofs.good_regime_bounds_2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
namespace good_state_structure
variable {s : Sc} (h : bounded_height_framework_2.schanuel_constants_2.good_state_structure s)
include h
theorem _root_.bounded_height_framework_2.schanuel_constants_2.good_state_structure.s_eq_lam : (s.s_eq_lam : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos_parameter_bounds_inequalities.le
theorem _root_.bounded_height_framework_2.schanuel_constants_2.good_state_structure.sq_2 (r : ℕ) : ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r : ℝ) = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ r := Real.coe_toNNReal _ (pow_pos h.good_state_pos r).le
theorem _root_.bounded_height_framework_2.schanuel_constants_2.good_state_structure.bounds_good_regime_parameter_bounds_3 : 0 < (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ∧ (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ 1 := ⟨h.w_pos 2, h.w_antitone (Nat.zero_le 2)⟩
theorem _root_.bounded_height_framework_2.schanuel_constants_2.good_state_structure.sc_bound : (epsilon_bound_v2 (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.bounds_good_regime_parameter_bounds_3
  have := h.lam_pos_parameter_bounds_inequalities
  rw [epsilon_bound_v2, hi_embedding, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.good_state_structure.le_eta : eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ (bounded_height_framework_2.schanuel_constants_2.inv_sq s) := by
  obtain ⟨h₀, h₁⟩ := h.bounds_good_regime_parameter_bounds_3
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end good_state_structure
def _root_.bounded_height_framework_2.schanuel_constants_2.choice_admissibility (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_log_bound (n : ℕ) (h₀ : 10 ≤ C₀)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ k ≤ 2 * n + 51, bounded_height_framework_2.schanuel_constants_2.choice_admissibility s (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) :=
  bounded_height_framework_2.schanuel_constants_2.log_bound_eventually_good_regime_eventual_bounds_4 n (C₀ := C₀) (by omega) _ le_rfl
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_condition (n : ℕ) (h₀ : 10 ≤ C₀)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ k l, 1 ≤ k →
    parameter_size_constraints_complexity_degree_bounds s n C₀ (term_inv (coeff_in_W_of_sum_mem (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_X_satisfies_property n (C₀ := C₀) (by omega),
    bounded_height_framework_2.schanuel_constants_2.lower_bound_one_eventually n (C₀ := C₀) (by omega)] with s h_good_regime hb k l hk
  refine h_good_regime _ _ (le_trans ?_ (weight_function_monotone_in_k hb hk)) (construction_satisfies_property_good_regime_eventual_bounds (s.sc_lower_bound_sc_parameter_definitions n C₀ k) l)
  simp [Sc.weight_function_sieve_bilinear_intersection_axioms]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_existence_E (n : ℕ) (h₀ : 10 ≤ C₀)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ k l, 1 ≤ k → ∀ p : divisibility_constraints_full C₀ s.J,
    ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E (term_inv (coeff_in_W_of_sum_mem (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_condition n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_lift_to_zmod] with s h_good_regime hat k l hk using hat (h_good_regime k l hk)
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_gap_bound_good_regime_eventual_bounds_3 (n : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
    (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)), ∀ j ≤ n, ∀ E, proper_analytic_action_data E → hermitian_norm (T.G j E) ≤ 1 := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.good_state_ae,
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay n 0 0 (bounded_height_framework_2.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (sup_det_nonneg _), (T.norm_moment_bound j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * eval_option_pl_u (bounded_height_framework_2.schanuel_constants_2.inv_sq s) ≤ j * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) 2 := mul_le_mul_of_nonneg_left hs.le_eta (Nat.cast_nonneg _)
    _ ≤ n * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) 1 := mul_le_mul hj' (hs.w_antitone one_le_two) (hs.w_pos _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [bounded_height_framework_2.schanuel_constants_2.scaled_lambda] using hn
section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
variable [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]
end Cone
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework_2.schanuel_constants_2.eventually_rational_approximation_step (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 3 * c + 10 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ {q : ℕ} [NeZero q] (W : product_finite_type → ZMod q) (u : A.M.F) (R D : ℝ),
    proper_analytic_action_data W → bounded_height_framework_2.schanuel_constants_2.choice_admissibility s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 + 1) (D + s.lam ^ C') ∧ hermitian_norm v ≤ hermitian_norm u + s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) / 20 + 2 ∧
      almost_every_def (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => dist (A.fiber_map_x p.1 v) (A.fiber_map_x p.1 u ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, normalized_approx, hF⟩ := bounded_height_framework_2.schanuel_constants_2.rational_approx_local_system hA 1 (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_m, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework_2.schanuel_constants_2.sum_rational_approximation hA h₀ (c + 2) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.good_state_ae,
    hF,
    height_product_bound_height_invariance_and_dependence,
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 (C₁ + 1) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))] with s hs hF height_product_bound_height_invariance_and_dependence left_kernel_of_one_minus_eps q _ W u R D hW hq hu hR hD
  clear h_shift_bound normalized_approx h_m
  have hH : 400 * H W ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_f_exists_2, h_eventually_nonzero⟩ := hF W hW.1 (by linarith [entropy_nonnegativity_finite_probability_entropy W])
  have h_log_f := h_f_exists_2.smul hA s.s_eq_lam
  rw [hs.s_eq_lam, ← pow_succ'] at h_log_f
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have ht := hs.good_state_pos
  obtain ⟨v, ratio_le_sum_cross, of_target, red⟩ := height_product_bound_height_invariance_and_dependence u _ _ _ _ _ hu h_log_f (hR.trans (hs.two_pow_q_le_C (by omega)))
    (by linarith [hs.lam_t_sq_bound, hs.two_pow_q_le_C (show 2 ≤ c + 2 by omega), show 0 < s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 by positivity])
    (hD.trans (hs.J_le_J_cubed_good_regime_parameter_bounds_3)) (by linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_3])
  refine ⟨v, ratio_le_sum_cross.mono le_rfl ?_, ?_, red.mono (hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (by omega)) fun p hp => ?_⟩
  · linarith [hs.nat_sum_power_bound (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_remaining_3 : hermitian_norm (algebraic_zeros_property A.toadmissible_structure_entropy_decomposition_determinant W) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [gaussian_variance_eq_entropy hW.1]; linarith) (by positivity) |>.2
    have h_norm_bound_11 : hermitian_norm (s.s_eq_lam • F) ≤ s.lam * ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) / 20 + s.sc_inv_lam_pow_c 1) := by
      rw [gauss_valuation_smul, hs.s_eq_lam]
      gcongr
      linarith [norm_triangle_inequality_metric_norm_inequalities F (algebraic_zeros_property A.toadmissible_structure_entropy_decomposition_determinant W)]
    linarith [norm_triangle_inequality_metric_norm_inequalities v (u ⊞₂ s.s_eq_lam • F), norm_subadditive_sieve_projection_bounds u (s.s_eq_lam • F), hs.g_le_one (c + 2), hs.lam_times_g_one_eq_one]
  · have h_main_bound_3 : dist (A.fiber_map_x p.1 (s.s_eq_lam • F)) (s.s_eq_lam • algebraic_zeros_property (A.res p.1) W) ≤ 1 := by
      rw [adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hs.s_eq_lam, ← projection_of_limit_equals_limit_of_restriction p.1 hW.1, ← hs.lam_times_g_one_eq_one]
      gcongr
      exact (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans h_eventually_nonzero
    have := shift_isometry (A.fiber_map_x p.1 u) (A.fiber_map_x p.1 (s.s_eq_lam • F)) (A.fiber_map_x p.1 u) (s.s_eq_lam • algebraic_zeros_property (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.fiber_map_x p.1 v) (A.fiber_map_x p.1 u ⊞₂ A.fiber_map_x p.1 (s.s_eq_lam • F))
      (A.fiber_map_x p.1 u ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) W), hs.g_le_one (c + 2)]
theorem _root_.bounded_height_framework_2.schanuel_constants_2.rational_approximation_iteration (r k c : ℕ) (hk : 1 ≤ k)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_growth_bound_2 : r + 1 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) (h_shift_bound : 30 * k + 79 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) (c_bound_2 : c + 3 * k + 17 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) {Γ : Type} (Z : product_finite_type → Γ)
    {q : ℕ} [NeZero q] (W : product_finite_type → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → proper_analytic_action_data W → bounded_height_framework_2.schanuel_constants_2.choice_admissibility s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ almost_every_def (2 * s.sc_inv_lam_pow_c 1) fun p =>
      dist (A.fiber_map_x p.1 w) ((𝒮 p).map_2 (proj_onto_config_range Z ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • yo p ⊞₂ s.s_eq_lam • algebraic_zeros_property (𝒮 p).W W))) ≤
        (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ r * dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (yo p)) + 3) := by
  obtain ⟨C₁, normalized_approx, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework_2.schanuel_constants_2.eventually_rational_approximation_step hA h₀ (k + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_m, h_vf_bound⟩ := bounded_height_framework_2.schanuel_constants_2.existence_approximate_solution (n := n) hA h₀ (k + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.good_state_ae,
    height_product_bound_height_invariance_and_dependence,
    h_vf_bound,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 4 r (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 1 (c + C₁ + 2) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))]
    with s hs height_product_bound_height_invariance_and_dependence h_vf_bound hr left_kernel_of_one_minus_eps 𝒮 Γ Z q _ W y yo morphism_evaluation_at_points hW hq hy
  clear h_growth_bound_2 h_shift_bound c_bound_2 normalized_approx h_m
  have h_cont_diff := hy.smul hA ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r)
  rw [hs.sq_2] at h_cont_diff
  have weight : ∀ m, 4 * ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lam_pos_parameter_bounds_inequalities m).le
  have hrange : (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ r * s.lam ^ k + s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lam_t_sq_bound, hs.two_pow_q_le_C (show 2 ≤ k + 1 by omega), hs.valuation_pow_lt_iff (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have h_approx_bound_13 : (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.two_pow_q_le_C (show c + 1 ≤ c + C₁ + 1 by omega), hs.valuation_pow_lt_iff (show C₁ < c + C₁ + 1 by omega),
      hs.q_pow_ge_one (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.two_pow_q_le_C (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 := mul_pos hs.lam_pos_parameter_bounds_inequalities (pow_pos hs.good_state_pos 2)
  obtain ⟨v, ratio_le_sum_cross, -, h_weight_bound_7⟩ := height_product_bound_height_invariance_and_dependence W _ _ _ hW hq h_cont_diff (by linarith) (by linarith [hs.q_pow_ge_one C₁])
  obtain ⟨w, hw, -, h_schanuel⟩ := h_vf_bound 𝒮 Z v _ _ (fun p => (bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • yo p ⊞₂ s.s_eq_lam • algebraic_zeros_property (𝒮 p).W W) morphism_evaluation_at_points ratio_le_sum_cross (by linarith)
    (by linarith [hs.J_le_two_J_sq])
  refine ⟨w, hw.mono hrange ?_, (h_weight_bound_7.holds_for_and h_schanuel).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left h_approx_bound_13 _).trans (hs.nat_sum_power_bound (by omega) (by omega))
  · linarith [hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (show 1 ≤ k + 1 by omega)]
  · have := shift_isometry (A.fiber_map_x p.1 ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • y)) (s.s_eq_lam • algebraic_zeros_property (A.res p.1) W) ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • (𝒮 p).map_2 (yo p))
      (s.s_eq_lam • algebraic_zeros_property (A.res p.1) W)
    rw [dist_self, adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hs.sq_2, ← adelic_structure.proj_smul_x] at this
    have h_tau_eq : (𝒮 p).map_2 ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • yo p ⊞₂ s.s_eq_lam • algebraic_zeros_property (𝒮 p).W W) =
        (bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • (𝒮 p).map_2 (yo p) ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) W := by
      rw [dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_commutes_with_locus _ hW.1]
    have h₂ := hp.2
    rw [h_tau_eq] at h₂
    linarith [hp.1, hs.g_le_one (k + 1), dist_triangle (A.fiber_map_x p.1 v)
      (A.fiber_map_x p.1 ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • y) ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) W) ((bounded_height_framework_2.schanuel_constants_2.sq_2 s) r • (𝒮 p).map_2 (yo p) ⊞₂ s.s_eq_lam • algebraic_zeros_property (A.res p.1) W)]
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
