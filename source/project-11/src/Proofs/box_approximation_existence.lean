module

public import Proofs.sc_parameter_definitions
public import Proofs.counting_bound_approximation
import Proofs.smoothed_distance_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space weighted_triple_approximation

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} [W.IsDense]
theorem equicontinuous_dist_bound [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : pairwise_approximate_independence δ x fun E => ϱ • kernel_quotient_path_construction W E) {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists : uniform_random_variable E')
    (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  equiv_dist_upper_bound hx h hE h_k_exists hτ h2

private theorem sqrt_bound_eventually_probabilistic_independence_bounds_2 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in sc_filter, ∀ x : ℝ,
    x ≤ c * s.t * s.sc_inv_t_pow_a (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.sc_inv_t_pow_a b * s.lam := by
  filter_upwards [t_power_times_seq_decay c 1 (2 * b), seqs_positive_antitone, lam_dominates_constant 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.sc_inv_t_pow_a b ^ 2 = s.sc_inv_t_pow_a (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)

theorem box_approximation_existence_probabilistic_independence_bounds_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (p : divisibility_constraints_full C₀ s.J)
    (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : tower_data_probabilistic_independence_bounds W n s.lam s.inv_sq) (j : ℕ), j < n →
    ∀ B : Box (s.S_bound n C₀ (ex n j + 1)) (s.S_bound n C₀ (ex n j)), ∃ z : W.M.F, stabilizer_of_fixed_point (shifted_pair B.X B.Y) z ∧
      (∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.Y) → dist z (s.s_eq_lam • kernel_quotient_path_construction W B.X ⊞₂ s.s_eq_lam • T.G j E) ≤ 1) ∧
      (norm_from_origin (proj_onto_special_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) ≤ s.sc_inv_t_pow_a a * s.lam →
        approx_condition_A T j (s.sc_inv_t_pow_a a' * s.lam) (transport_point_along_coloring B.Box_g6_eval (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [prime_components_large_eventually h₀, power_satisfies_condition_eventually n C₀, sc_eventual_bounds n h₀, eventually_two_le_t_le_lam_le_J, sqrt_bound_eventually_probabilistic_independence_bounds_2 40 (a' + 1), t_power_times_seq_decay 3 0 a',
    seq1_times_lam_ge_one (a' + 1), seq1_times_lam_ge_one (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have total_cost_group_permutation_cost_bounds : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, cubic_polynomial_log_height_main_inequality, of_target, main⟩ := existence_of_good_center (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [total_cost_group_permutation_cost_bounds] at of_target main
  refine ⟨z, cubic_polynomial_log_height_main_inequality, fun E hE => (of_target E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.sc_inv_t_pow_a (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem box_approximation_with_delta (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in sc_filter, ∀ (p : divisibility_constraints_full C₀ s.J)
    (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense] (T : tower_data_probabilistic_independence_bounds W n s.lam s.inv_sq) (j : ℕ), j < n →
    ∀ (B : Box (s.S_bound n C₀ (ex n (j + 1) + 1)) (s.S_bound n C₀ 1)) (δ : ℝ) (yh), approx_condition_D T j δ yh →
    ∃ z : W.M.F, stabilizer_of_fixed_point (shifted_pair B.X B.Y) z ∧
      (∀ E₁ E₂, zmod_equidistribution_main s E₁ (zmod_to_int_lift B.X) → zmod_equidistribution_main s E₂ (zmod_to_int_lift B.Y) → dist z (yh E₁ ⊞₂ s.s_eq_lam • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.sc_inv_t_pow_a a * s.lam → norm_from_origin (proj_onto_special_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) ≤ s.sc_inv_t_pow_a a * s.lam →
        norm_from_origin (proj_onto_special_set (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z))) ≤ s.sc_inv_t_pow_a a * s.lam →
        ∀ E, zmod_equidistribution_main s E (zmod_to_int_lift B.Box_g6_eval) → dist (proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.inv_sq s.lam) B z)) (T.q j E) ≤ s.sc_inv_t_pow_a a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [prime_components_large_eventually h₀, power_satisfies_condition_eventually n C₀, sc_eventual_bounds n h₀, eventually_two_le_t_le_lam_le_J, sqrt_bound_eventually_probabilistic_independence_bounds_2 320 b, sqrt_bound_eventually_probabilistic_independence_bounds_2 572 c, t_power_times_seq_decay 17 0 a',
    seq1_times_lam_ge_one (2 * b + 1 + 1), seqs_positive_antitone, sc_t_lower_bound_eventually (2 * √(n + 1))] with
    s hp ok sz ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ root frame_e_is_root_of_cubic last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have total_cost_group_permutation_cost_bounds : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, cubic_polynomial_log_height_main_inequality, of_target, main⟩ := main_existence_with_error_bound_weighted_triple_approximation (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, total_cost_group_permutation_cost_bounds] at of_target main
  refine ⟨z, cubic_polynomial_log_height_main_inequality, fun E₁ E₂ h₁ h₂ => (of_target E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.sc_inv_t_pow_a (2 * b + 1 + 1) * s.lam with hx
  have image_of_X_in_quotient : x ≤ s.sc_inv_t_pow_a b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have point_y_coordinate : s.sc_inv_t_pow_a b * s.lam ≤ s.sc_inv_t_pow_a c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have opaque_satisfies_relation_at_tau : s.sc_inv_t_pow_a b * s.lam ≤ s.lam * s.t := by
    have : s.sc_inv_t_pow_a b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := frame_e_is_root_of_cubic (22 * (s.sc_inv_t_pow_a b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.sc_inv_t_pow_a b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.sc_inv_t_pow_a b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h_mul_le_mul_9 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h_mul_le_mul_9
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
