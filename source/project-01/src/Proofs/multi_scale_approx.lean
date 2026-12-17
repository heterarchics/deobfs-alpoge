module
public import Proofs.sc_parameter_definitions
public import Proofs.counting_bound_approximation
import Proofs.smoothed_distance_bound
public import Proofs.schanuel_growth_parameters
public import Proofs.decoding_center_bound
public import Proofs.box_approximation_existence

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space weighted_triple_approximation
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} [W.IsDense]
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.sqrt_upper_bound_eventually (c : ℝ) (b : ℕ)
    (hT : c ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.T) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ x : ℝ,
    x ≤ c * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b * s.lam := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay c 1 (2 * b) hT,
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b ^ 2 = (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.bounded_height_framework_2.schanuel_constants_2.dense_subspace_approximation_existence (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_growth_bound_2 : 2 * a' + 5 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J)
    (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) (j : ℕ), j < n →
    ∀ B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)), ∃ z : W.M.F, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) z ∧
      (∀ E, zmod_equidistribution_main s E (term_inv B.Y) → dist z (s.s_eq_lam • algebraic_zeros_property W B.X ⊞₂ s.s_eq_lam • T.G j E) ≤ 1) ∧
      (hermitian_norm (proj_onto_special_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B z)) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam →
        approx_condition_A T j ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam) (transport_point_along_coloring B.Box_g6_eval (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.prime_components_large_eventually h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_power_satisfaction n C₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_monotone_sequence n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.sqrt_upper_bound_eventually 40 (a' + 1) (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay 3 0 a' (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seq1_times_lam_ge_one (a' + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.seq1_times_lam_ge_one (2 * (a' + 1) + 1 + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))] with s hp ok sz ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ root last one one' p W _ T j hj B
  clear h_growth_bound_2
  have hl : 0 < s.lam := by linarith
  have threshold_power : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, weighted_homogeneous_sum_height_bounds, of_target, main⟩ := bounded_height_framework_2.schanuel_constants_2.existence_of_good_center (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [threshold_power] at of_target main
  refine ⟨z, weighted_homogeneous_sum_height_bounds, fun E hE => (of_target E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s))])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.box_approximation_with_delta (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_growth_bound_2 : 4 * a' + 11 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (p : divisibility_constraints_full C₀ s.J)
    (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : bounded_computable_fn W n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)) (j : ℕ), j < n →
    ∀ (B : Box (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ 1)) (δ : ℝ) (yh), approx_condition_D T j δ yh →
    ∃ z : W.M.F, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) z ∧
      (∀ E₁ E₂, zmod_equidistribution_main s E₁ (term_inv B.X) → zmod_equidistribution_main s E₂ (term_inv B.Y) → dist z (yh E₁ ⊞₂ s.s_eq_lam • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam → hermitian_norm (proj_onto_special_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B z)) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam →
        hermitian_norm (proj_onto_special_set (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B z))) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a * s.lam →
        ∀ E, zmod_equidistribution_main s E (term_inv B.Box_g6_eval) → dist (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B z)) (T.q j E) ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.prime_components_large_eventually h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_power_satisfaction n C₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_monotone_sequence n h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.sqrt_upper_bound_eventually 320 b (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.sqrt_upper_bound_eventually 572 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.t_power_times_seq_decay 17 0 a' (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seq1_times_lam_ge_one (2 * b + 1 + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t (2 * √(n + 1)) (bounded_height_framework_2.schanuel_constants_2.two_sqrt_n_plus_one_le_T n)] with
    s hp ok sz ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ root frame_e_is_root_of_cubic last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear h_growth_bound_2
  have hl : 0 < s.lam := by linarith
  have threshold_power : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, weighted_homogeneous_sum_height_bounds, of_target, main⟩ := bounded_height_framework_2.schanuel_constants_2.exists_center_with_decoding_bound (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, threshold_power] at of_target main
  refine ⟨z, weighted_homogeneous_sum_height_bounds, fun E₁ E₂ h₁ h₂ => (of_target E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) (2 * b + 1 + 1) * s.lam with hx
  have image_of_X_in_quotient : x ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have point_y_coordinate : (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b * s.lam ≤ (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have opaque_satisfies_relation_at_tau : (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b * s.lam ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by
    have : (bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := frame_e_is_root_of_cubic (22 * ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b * s.lam) * (4 * (s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) + 22 * ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * ((bounded_height_framework_2.schanuel_constants_2.scaled_lambda s) b * s.lam)) (s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h_mul_le_mul_15 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h_mul_le_mul_15
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
