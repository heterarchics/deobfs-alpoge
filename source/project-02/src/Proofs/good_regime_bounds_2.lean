module

public import Proofs.rational_approximation_shadow
public import Proofs.good_regime_bounds
import Proofs.submodule_vanishing_filter

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
open normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

namespace tree_data_validity
variable {s : Sc} (h : tree_data_validity s)
include h
theorem s_eq_lam : (s.s_eq_lam : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos_parameter_bounds_inequalities.le
theorem valuation_subring_ring_hom_quadratic_adjoin_valuation (r : ℕ) : (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.good_state_pos r).le
theorem rm_plus_one_iterate_bound : 0 < s.inv_sq ∧ s.inv_sq ≤ 1 := ⟨h.w_pos 2, h.w_antitone (Nat.zero_le 2)⟩
theorem sc_bound : (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.rm_plus_one_iterate_bound
  have := h.lam_pos_parameter_bounds_inequalities
  rw [epsilon_bound_v2, hi_embedding, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem le_eta : kernel_weight s.inv_sq ≤ s.inv_sq := by
  obtain ⟨h₀, h₁⟩ := h.rm_plus_one_iterate_bound
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end tree_data_validity

def MainHypothesis (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem eventually_log_bound (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ k ≤ 2 * n + 51, MainHypothesis s (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) :=
  log_bound_eventually_good_regime_eventual_bounds_4 n (by omega) _
theorem ex_upper_bound_probabilistic_independence_bounds_2 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
theorem ex_lower_bound_good_regime_eventual_bounds (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
theorem valuation_mono_divisor {s : Sc} (h : 1 ≤ s.lift_to_extended_index n C₀) {k k' : ℕ} (hk : k ≤ k') : s.weight_function_sieve_bilinear_intersection_axioms n C₀ k ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2
theorem eventually_condition (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ k l, 1 ≤ k →
    parameter_size_constraints_complexity_degree_bounds s n C₀ (zmod_to_int_lift (mv_polynomial_var_image (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) := by
  filter_upwards [eventually_X_satisfies_property n (C₀ := C₀) (by omega), prime_power_bound_eventually n (C₀ := C₀) (by omega)] with s h_good_regime hb k l hk
  refine h_good_regime _ _ (le_trans ?_ (valuation_mono_divisor hb hk)) (construction_satisfies_property_good_regime_eventual_bounds (s.sc_lower_bound_sc_parameter_definitions n C₀ k) l)
  simp [Sc.weight_function_sieve_bilinear_intersection_axioms]
theorem eventually_existence_E (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ k l, 1 ≤ k → ∀ p : divisibility_constraints_full C₀ s.J,
    ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), zmod_equidistribution_main s E (zmod_to_int_lift (mv_polynomial_var_image (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) l)) := by
  filter_upwards [eventually_condition n h₀, parameter_size_constraints_complexity_degree_bounds.hat] with s h_good_regime hat k l hk using hat (h_good_regime k l hk)
theorem eventually_gap_bound_good_regime_eventual_bounds_3 (n : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
    (T : dynamical_system_data W n s.lam s.inv_sq), ∀ j ≤ n, ∀ E, uniform_random_variable E → norm_from_origin (T.G j E) ≤ 1 := by
  filter_upwards [good_state_ae, t_power_times_seq_decay n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_2 _), (T.norm_moment_bound j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * kernel_weight s.inv_sq ≤ j * s.scaled_lambda 2 := mul_le_mul_of_nonneg_left hs.le_eta (Nat.cast_nonneg _)
    _ ≤ n * s.scaled_lambda 1 := mul_le_mul hj' (hs.w_antitone one_le_two) (hs.w_pos _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.scaled_lambda] using hn

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
omit [katet_metric_space X] in
theorem norm_triangle_inequality_metric_norm_inequalities (x y : X) : norm_from_origin x ≤ norm_from_origin y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)
theorem norm_subadditive_sieve_projection_bounds (x y : X) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by simpa [norm_from_origin] using shift_isometry x y 0 0
variable [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] [SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 X]
theorem projection_is_fixed_point {Γ : Type} (Z : product_finite_type → Γ) (u : X) : stabilizer_of_fixed_point Z (proj_onto_config_range Z u) := (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed Z).1 (config_range_nonempty_closed Z).2 u).1
theorem holds_at_zero {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_fixed_point Z (0 : X) := fun g _ => smul_zero_eq_zero_indexed_family_kernel_2 g
end Cone

variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_rational_approximation_step (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ {q : ℕ} [NeZero q] (W : product_finite_type → ZMod q) (u : A.M.F) (R D : ℝ),
    uniform_random_variable W → MainHypothesis s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ norm_from_origin v ≤ norm_from_origin u + s.lam * s.t / 20 + 2 ∧
      almost_every_def (s.sc_inv_lam_pow_c 1) fun p : divisibility_constraints_full C₀ s.J => dist (A.fiber_map_x p.1 v) (A.fiber_map_x p.1 u ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W) ≤ 2 := by
  obtain ⟨C₁, hF⟩ := rational_approx_local_system hA 1
  obtain ⟨C₂, height_product_bound_height_invariance_and_dependence⟩ := sum_rational_approximation hA h₀ (c + 2)
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [good_state_ae, hF, height_product_bound_height_invariance_and_dependence, J_dominates_poly_in_lam 1 (C₁ + 1)] with s hs hF height_product_bound_height_invariance_and_dependence left_kernel_of_one_minus_eps q _ W u R D hW hq hu hR hD
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_f_exists_3, h_eventually_nonzero⟩ := hF W hW.1 (by linarith [entropy_nonnegativity_finite_probability_entropy W])
  have h_log_f := h_f_exists_3.smul hA s.s_eq_lam
  rw [hs.s_eq_lam, ← pow_succ'] at h_log_f
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have ht := hs.good_state_pos
  obtain ⟨v, frame_derivative_formula, of_target, red⟩ := height_product_bound_height_invariance_and_dependence u _ _ _ _ _ hu h_log_f (hR.trans (hs.two_pow_q_le_C (by omega)))
    (by linarith [hs.lam_t_sq_bound, hs.two_pow_q_le_C (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.J_le_J_cubed_good_regime_parameter_bounds_3)) (by linarith [hs.J_le_J_cubed_good_regime_parameter_bounds_3])
  refine ⟨v, frame_derivative_formula.mono le_rfl ?_, ?_, red.mono (hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (by omega)) fun p hp => ?_⟩
  · linarith [hs.nat_sum_power_bound (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_remaining_4 : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [gaussian_variance_eq_entropy hW.1]; linarith) (by positivity) |>.2
    have h_norm_bound_7 : norm_from_origin (s.s_eq_lam • F) ≤ s.lam * (s.t / 20 + s.sc_inv_lam_pow_c 1) := by
      rw [norm_smul_normed_cone_structure, hs.s_eq_lam]
      gcongr
      linarith [norm_triangle_inequality_metric_norm_inequalities F (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W)]
    linarith [norm_triangle_inequality_metric_norm_inequalities v (u ⊞₂ s.s_eq_lam • F), norm_subadditive_sieve_projection_bounds u (s.s_eq_lam • F), hs.g_le_one (c + 2), hs.lam_times_g_one_eq_one]
  · have h_main_bound_4 : dist (A.fiber_map_x p.1 (s.s_eq_lam • F)) (s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W) ≤ 1 := by
      rw [adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hs.s_eq_lam, ← projection_of_limit_equals_limit_of_restriction p.1 hW.1, ← hs.lam_times_g_one_eq_one]
      gcongr
      exact (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans h_eventually_nonzero
    have := shift_isometry (A.fiber_map_x p.1 u) (A.fiber_map_x p.1 (s.s_eq_lam • F)) (A.fiber_map_x p.1 u) (s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.fiber_map_x p.1 v) (A.fiber_map_x p.1 u ⊞₂ A.fiber_map_x p.1 (s.s_eq_lam • F))
      (A.fiber_map_x p.1 u ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W), hs.g_le_one (c + 2)]

theorem rational_approximation_iteration (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) {Γ : Type} (Z : product_finite_type → Γ)
    {q : ℕ} [NeZero q] (W : product_finite_type → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → uniform_random_variable W → MainHypothesis s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ almost_every_def (2 * s.sc_inv_lam_pow_c 1) fun p =>
      dist (A.fiber_map_x p.1 w) ((𝒮 p).map_2 (proj_onto_config_range Z (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r • yo p ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (𝒮 p).W W))) ≤
        s.t ^ r * dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (yo p)) + 3 := by
  obtain ⟨C₁, height_product_bound_height_invariance_and_dependence⟩ := eventually_rational_approximation_step hA h₀ (k + 1)
  obtain ⟨C₂, h_vf_bound⟩ := existence_approximate_solution (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [good_state_ae, height_product_bound_height_invariance_and_dependence, h_vf_bound, lam_dominates_poly_in_t 4 r, J_dominates_poly_in_lam 1 (c + C₁ + 2)]
    with s hs height_product_bound_height_invariance_and_dependence h_vf_bound hr left_kernel_of_one_minus_eps 𝒮 Γ Z q _ W y yo morphism_evaluation_at_points hW hq hy
  have h_cont_diff := hy.smul hA (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r)
  rw [hs.valuation_subring_ring_hom_quadratic_adjoin_valuation] at h_cont_diff
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lam_pos_parameter_bounds_inequalities m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lam_t_sq_bound, hs.two_pow_q_le_C (show 2 ≤ k + 1 by omega), hs.lam_pow_strict_growth_good_regime_parameter_bounds_3 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have h_approx_bound_16 : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.two_pow_q_le_C (show c + 1 ≤ c + C₁ + 1 by omega), hs.lam_pow_strict_growth_good_regime_parameter_bounds_3 (show C₁ < c + C₁ + 1 by omega),
      hs.q_pow_ge_one (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.two_pow_q_le_C (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lam_pos_parameter_bounds_inequalities (pow_pos hs.good_state_pos 2)
  obtain ⟨v, frame_derivative_formula, -, h_weight_bound_6⟩ := height_product_bound_height_invariance_and_dependence W _ _ _ hW hq h_cont_diff (by linarith) (by linarith [hs.q_pow_ge_one C₁])
  obtain ⟨w, hw, -, h_schanuel⟩ := h_vf_bound 𝒮 Z v _ _ (fun p => s.valuation_subring_ring_hom_quadratic_adjoin_valuation r • yo p ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (𝒮 p).W W) morphism_evaluation_at_points frame_derivative_formula (by linarith)
    (by linarith [hs.J_le_two_J_sq])
  refine ⟨w, hw.mono hrange ?_, (h_weight_bound_6.and_2_x h_schanuel).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left h_approx_bound_16 _).trans (hs.nat_sum_power_bound (by omega) (by omega))
  · linarith [hs.sc_inv_lam_pow_antitone_good_regime_parameter_bounds_3 (show 1 ≤ k + 1 by omega)]
  · have := shift_isometry (A.fiber_map_x p.1 (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r • y)) (s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W) (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r • (𝒮 p).map_2 (yo p))
      (s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W)
    rw [dist_self, adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, hs.valuation_subring_ring_hom_quadratic_adjoin_valuation, ← adelic_structure.proj_smul_x] at this
    have h_tau_eq : (𝒮 p).map_2 (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r • yo p ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (𝒮 p).W W) =
        s.valuation_subring_ring_hom_quadratic_adjoin_valuation r • (𝒮 p).map_2 (yo p) ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W := by
      rw [dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_commutes_with_locus _ hW.1]
    have h₂ := hp.2
    rw [h_tau_eq] at h₂
    linarith [hp.1, hs.g_le_one (k + 1), dist_triangle (A.fiber_map_x p.1 v)
      (A.fiber_map_x p.1 (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r • y) ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W) (s.valuation_subring_ring_hom_quadratic_adjoin_valuation r • (𝒮 p).map_2 (yo p) ⊞₂ s.s_eq_lam • kernel_quotient_path_construction (A.res p.1) W)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
