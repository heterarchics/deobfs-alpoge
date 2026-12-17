module
public import Proofs.rational_approximation_2
public import Proofs.energy_decrease_bounds
public import Proofs.schanuel_constants_filter
public import Proofs.eventual_rational_approximation
public import Proofs.eventually_neron_bounds
public import Proofs.rational_approximation_bounds_2
public import Proofs.rational_approximation_conditions
public import Proofs.probabilistic_energy_decrease
public import Proofs.diophantine_approximation_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework.schanuel_constants.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.bounded_height_framework.schanuel_constants.almost_everywhere_main_result
    [bounded_height_framework.schanuel_constants.bounded_by_m (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants.good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n → ∀ (B : box_of_consecutive_weights s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), rat_lift_offset_structure d 𝒮 B G ε' D' → galois_descent_data_galois_descent_heights d 𝒮 B y R D ε → row_op_closed_property B y G ς e →
    almost_every_def (ε + ε' + ς) fun p => ∃ yo, approx_condition_A (𝒮 p).T j (ε * s.lam) yo ∧
      approx_condition_B (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.S_bound n C₀ (ex n j)) yo ∧
      dist (A.res_functorial_map p.1 y) ((𝒮 p).map_2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [bounded_height_framework.schanuel_constants.good_state_ae,
    bounded_height_framework.schanuel_constants.eventually_existence_E n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.ramsey_and hG.lift).ramsey_and move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, of_target⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.box_nat (ex_lower_bound_good_regime_eventual_bounds n j) p
  have weight := mul_le_mul_of_nonneg_right hs.sc_bound (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (main_error_bound_step (𝒮 p) (s.sc_lower_bound_sc_parameter_definitions n C₀ _) (s.sc_lower_bound_sc_parameter_definitions n C₀ _) B hj.le sh.eqv of_target lift move).mono
    (by linarith), of_target⟩
include hA
theorem _root_.bounded_height_framework.schanuel_constants.iterate (b : ℕ) (hb : 0 < b)
    [bounded_height_framework.schanuel_constants.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants.bounded_by_m (C₀ : ℝ)] [bounded_height_framework.schanuel_constants.bounded_by_m (C : ℝ)] (h_growth_bound_3 : 9 * b + 18 ≤ bounded_height_framework.schanuel_constants.growth_parameters.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ bounded_height_framework.schanuel_constants.growth_parameters.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants.good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j : ℕ),
    j < n → ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), rat_lift_offset_structure d 𝒮 B G (s.scaled_lambda a) (s.lam ^ c) →
    ∃ y, galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.scaled_lambda b) ∧ row_op_closed_property B y G (s.scaled_lambda b) (3 * (s.scaled_lambda b * s.lam) + 1))) := by
  obtain ⟨a₁, normalized_approx, house_one_le_one_house_function_and_theta_polynomials⟩ := bounded_height_framework.schanuel_constants.one_2 (n := n) hA h₀ (b + (2 * b + 3)) (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨a₂, h_m, reduce_polynomial_identity_to_S⟩ := bounded_height_framework.schanuel_constants.iterative_step_existence (n := n) hA h₀ (b + (2 * b + 3)) (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c h_shift_bound => ?_⟩
  obtain ⟨C₁, h_c3, house_one_le_one_house_function_and_theta_polynomials⟩ := house_one_le_one_house_function_and_theta_polynomials c (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_c2, reduce_polynomial_identity_to_S⟩ := reduce_polynomial_identity_to_S c (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants.good_state_ae,
    house_one_le_one_house_function_and_theta_polynomials,
    reduce_polynomial_identity_to_S,
    bounded_height_framework.schanuel_constants.lam_dominates_poly_in_t 1 (2 * b + 3) (bounded_height_framework.schanuel_constants.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants.J_dominates_poly_in_lam 1 (C₁ + C₂ + 2) (bounded_height_framework.schanuel_constants.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega))]
    with s hs house_one_le_one_house_function_and_theta_polynomials reduce_polynomial_identity_to_S is_homogeneous_2 left_kernel_of_one_minus_eps 𝒮 j hj B G hG
  clear h_growth_bound_3 h_shift_bound normalized_approx h_m h_c3 h_c2
  set ε := s.scaled_lambda (b + (2 * b + 3)) with hε
  have hl := hs.sieve_lambda_positive
  have ht := hs.t
  have hε0 : 0 < ε := hs.w_pos _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have house_pow_le_pow_house : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have h_pow_lt_m : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have size_le_t_pow : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have lift_growth_bounds_height_bound_implication_chain : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.scaled_lambda b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) size_le_t_pow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.t_pow_times_shift _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lam_pow_strict_growth_good_regime_parameter_bounds_3 (show 2 < 3 by omega), hs.q_pow_ge_one 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lam_pow_sum_le_lam_pow_m (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.scaled_lambda b ^ 2 = s.scaled_lambda (2 * b) := by rw [Sc.scaled_lambda, Sc.scaled_lambda, ← pow_mul, mul_comm]
  refine (potential_function_termination (M := M) (N := fun y => norm_from_origin y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.scaled_lambda (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (good_function_structure_probabilistic_independence_bounds := fun y => row_op_closed_property B y G (s.scaled_lambda b) (3 * (s.scaled_lambda b * s.lam) + 1))
    (by have := hs.w_pos (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, multi_param_monotonicity hs hy (lift_growth_bounds_height_bound_implication_chain i hi).1 (lift_growth_bounds_height_bound_implication_chain i hi).2.1 (lift_growth_bounds_height_bound_implication_chain i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.scaled_lambda (2 * b) = s.t ^ 2 := by
      have := hs.t_pow_times_shift (2 * b) 0
      rw [zero_add, Sc.scaled_lambda, Sc.scaled_lambda, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.scaled_lambda, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right h_pow_lt_m (half_pos (mul_pos (hs.w_pos (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, h_red⟩ := house_one_le_one_house_function_and_theta_polynomials 𝒮 j hj B G (epsilon_monotonicity hG (hs.w_antitone (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) h_red 2⟩
  · intro i hi y hy h_red
    obtain ⟨hR, hD, he⟩ := lift_growth_bounds_height_bound_implication_chain i hi
    have h_norm_sq_eq_bilinear : norm_from_origin y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' h_red (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', h_degree_bound_22, move⟩ := reduce_polynomial_identity_to_S 𝒮 j hj B G y _ _ _ (epsilon_monotonicity hG (hs.w_antitone (by omega))) hy hR
      (by linarith) (by linarith [hs.pos_bounded hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.scaled_lambda b * s.lam) ^ 2) with small | cubic_growth_dominance
    · have : √Ψ ≤ s.scaled_lambda b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.w_pos b) hl).le, small⟩
      exact .inl (almost_every_def.mono move (hs.w_antitone (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', multi_param_monotonicity hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at cubic_growth_dominance
      linarith [mul_le_mul_of_nonneg_right (hs.f_strict_decay (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.bounded_height_framework.schanuel_constants.pair_satisfies {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants.bounded_by_m (C₀ : ℝ)] [bounded_height_framework.schanuel_constants.bounded_by_m (C : ℝ)] (h_growth_bound_3 : 9 * a' + 27 ≤ bounded_height_framework.schanuel_constants.growth_parameters.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ bounded_height_framework.schanuel_constants.growth_parameters.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (bounded_height_framework.schanuel_constants.eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c → bounded_height_framework.schanuel_constants.paired_orthogonality d n C₀ j a' C')) := by
  obtain ⟨a, normalized_approx, is_match_at⟩ := bounded_height_framework.schanuel_constants.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c h_shift_bound => ?_⟩
  obtain ⟨C', h_m, is_match_at⟩ := is_match_at c (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants.good_state_ae,
    bounded_height_framework.schanuel_constants.eventually_exists_box_and_function (n := n) h₀ h,
    is_match_at,
    bounded_height_framework.schanuel_constants.almost_everywhere_main_result (d := d) (n := n) h₀,
    bounded_height_framework.schanuel_constants.seq1_times_lam_ge_one (a' + 1) (bounded_height_framework.schanuel_constants.conditional_on_K_parameters (by intro _ _; omega))]
    with s hs h_exists_basis is_match_at hper one 𝒮
  clear h_growth_bound_3 h_shift_bound normalized_approx h_m
  obtain ⟨B, G, hG⟩ := h_exists_basis 𝒮
  obtain ⟨y, hy, move⟩ := is_match_at 𝒮 j hj B G (epsilon_monotonicity hG (hs.w_antitone (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.succ_bound a') hs.sieve_lambda_positive.le
  refine ⟨B.box_dim, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (epsilon_monotonicity hG (hs.w_antitone (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.succ_bound a', hs.w_pos (a' + 1)]) fun p ⟨yo, sh, hp, of_target⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), of_target.trans (by linarith)⟩⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
