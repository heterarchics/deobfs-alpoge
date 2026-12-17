import Proofs.padic_lipschitz_reduction
import Proofs.unit_exponential_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

namespace step_condition_diophantine_approximation_construction
variable {R : approximation_data_diophantine_approximation_construction K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem power_leq_exp_log_bound (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19

private theorem exp_log_leq_power_fifty {Q : ℕ} (hQ : 16 ≤ Q) :
    2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h₁ : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂ : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2 * Q) ^ 38 * 2 := by gcongr
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := by gcongr
    _ = Q ^ 50 := by ring

theorem top_level_bound_under_valid_dependency (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (hg : step_condition_diophantine_approximation_construction R q m) :
    top_level_bound K q (R.scaled_base_element q m) R.promoted_Z := by
  intro y e hy he h_total_coeff
  set Λ := R.scaled_base_element q m
  obtain ⟨g, hoff, hdist⟩ := hg.reduction_property_main h hs
  obtain ⟨-, -, -, -, implication_chain_2, -, -, inverse_action_parameter_compatibility_extension_inverse_action, -⟩ := group_action_approximation.auxiliary_result_from_hypothesis_bundle main_hypothesis_holds_multivariate_polynomial_homogeneous_3
      hypotheses_bundle_holds lattice_approximation.main_conjunction_holds_lattice_approximation
  have hsym : group_action_approximation.approx_indep_condition K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using inverse_action_parameter_compatibility_extension_inverse_action K.level R.I R.promoted_Z g⁻¹ y e _ _ 1 h_total_coeff
      (unit_construction_from_hypotheses h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm : norm_from_origin (g • y).shift_by_neg_mean = norm_from_origin y.shift_by_neg_mean := parameter_data_structure.norm_invariant_under_group_action_decaying_lambda_parameters g hy.1
  have hY : 0 ≤ norm_from_origin y.shift_by_neg_mean := norm_nonneg_normed_cone_structure_2 _
  have hQ : 16 ≤ K.Q := le_trans (by norm_num) h.q_lower_bound
  have hk₁ := power_leq_exp_log_bound K.Q
  have hk₂ := exp_log_leq_power_fifty hQ
  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 38 * K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃
  have h_int_map_ne_zero : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk₁
  have h_degree_expr : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk₂
  have h_two_k_bound : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk₃
  have half_pow_sq : √2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have quadratic_fourier_bound : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.level.sum_abs_finset :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.sum_abs_finset := h.low.1
  have hD := h.D0_pos
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_at_least_one
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.Q_pow_ge_one 10) hρ
  have hc : 2 * K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * (K.level.sum_abs_finset : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ *
      K.D₀ :=
    calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.error_term_def
      _ ≤ K.J := div_le_self h.j_positive.le (h.Q_pow_ge_one 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hD.le hX
  have h_sum_le_height : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * (K.level.sum_abs_finset : ℝ) ^ 2) ≤ K.level.eval_with_offset :=
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.eval_with_offset := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.level.alpha_real_definition <
      K.level.prime_count_in_range.card := by
    apply h.x_lt_card_of_le_q60_mu
    have e₁ := h.Q_pow_gap_exceeds_100 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.Q_pow_gap_exceeds_100 (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.alpha_real_definition ≤ 2 * (38 * K.Q) * K.μ := by
      gcongr
      exacts [h.sieve_constant.1, h.sieve_constant.2.1]
    rw [pow_one] at e₁
    nlinarith [h.Q_pow_ge_one 10, h.mu_at_least_one_constant_q_pow_bounds, h.Q_pos]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J := by
    have := h.lam_constant_positive; have := h.j_positive; positivity
  have ha' : 0 ≤ K.decaying_lambda 60 * K.J := mul_nonneg (h.pos_constant_q_pow_bounds_2 60).le h.j_positive.le
  have main := implication_chain_2 K.level R.I _ _ _ _ (hg.ratio_mod_p h hs) ha ha'
    (div_nonneg h.j_positive.le (h.Q_pow_positive 60).le) h.sieve_constant.1 (2 * k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 quadratic_fourier_bound h_sum_le_height hsym he hcard
  rw [half_pow_sq, hnorm] at main
  have hvol : (A.pl q).atom_2 Λ = 0 := ((A.pl q).norm_map_lipschitz_and_bilinear_bounds ((m : ℝ≥0) • R.y₀) 0).2.1
  have h_lub_zero : (A.pl q).atom_2 (g • Λ) = 0 := (A.degree_scalar_mult q g _).1.trans hvol
  have hinv : bilinear_lipschitz_energy.dual_function d q (g • Λ) (g • y) = bilinear_lipschitz_energy.dual_function d q Λ y :=
    (bilinear_lipschitz_energy.group_action_invariance_proof A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((bilinear_lipschitz_energy.lipschitz_conditions_equivalence A d q _ _ h_lub_zero hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have homogeneous_component_preserved_under_move : Real.log (q : ℕ) * (norm_from_origin y.shift_by_neg_mean * dist (g • Λ) Λ) ≤
      2 * K.decaying_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean :=
    calc _ ≤ Real.log (q : ℕ) * (norm_from_origin y.shift_by_neg_mean * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam_constant))) := by
          gcongr
      _ = (m * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam_constant) * norm_from_origin y.shift_by_neg_mean := by ring
      _ ≤ K.scaled_J_constant * (2 * (K.Q : ℝ) ^ 2 * K.lam_constant) * norm_from_origin y.shift_by_neg_mean := by
          have := h.lam_constant_positive
          gcongr
          linarith [hg.hi, h.good_seq_iterated_bound.1]
      _ = 2 * K.decaying_lambda 11 * K.J * norm_from_origin y.shift_by_neg_mean := by
          have h₁ := K.sequence_shift_identity 0
          rw [zero_add, K.sequence_at_zero] at h₁
          rw [← h.Q_pow_mul_cancel (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2 * (K.Q : ℝ) ^ 2 * norm_from_origin y.shift_by_neg_mean) * h₁
  have left_kernel_of_one_minus_eps := h.j_positive
  have hE : ∀ {i j : ℕ}, i ≤ j → K.decaying_lambda j * K.J ≤ K.decaying_lambda i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.antitone_constant_q_pow_bounds hij) left_kernel_of_one_minus_eps.le
  have h_k_exists : ∀ {i j : ℕ}, i < j → 100 * (K.decaying_lambda j * K.J) ≤ K.decaying_lambda i * K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.gap_exceeds_100 hij) left_kernel_of_one_minus_eps.le
  have c₀ : (K.Q : ℝ) ^ 8 * K.lam_constant * K.J / 2 ^ k ≤ K.decaying_lambda 11 * K.J :=
    calc _ ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (h.Q_pow_positive 19) h_int_map_ne_zero
      _ = K.decaying_lambda 11 * K.J := by
          have := h.Q_pos.ne'
          rw [K.sequence_formula]
          field_simp
  have c₁ : ((K.Q : ℝ) ^ 8 * K.lam_constant * K.J / 2 ^ k + 2 * (K.decaying_lambda 60 * K.J) +
      2 * K.decaying_lambda 11 * K.J) * norm_from_origin y.shift_by_neg_mean ≤ K.decaying_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), h_k_exists (i := 10) (j := 11) (by norm_num),
      mul_pos (h.pos_constant_q_pow_bounds_2 11) left_kernel_of_one_minus_eps]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam_constant * K.J +
      2 * (K.decaying_lambda 60 * K.J)) ≤ (K.Q : ℝ) ^ 11 * K.lam_constant * K.J := by
    have hP : 0 < K.lam_constant * K.J := mul_pos h.lam_constant_positive left_kernel_of_one_minus_eps
    have b₁ : K.decaying_lambda 60 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.sequence_at_zero] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.Q_pow_ge_one 8))).trans_eq (by ring)
    have b₂ := h.Q_pow_gap_exceeds_100 (i := 9) (j := 10) (by norm_num)
    have b₃ := h.Q_pow_gap_exceeds_100 (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152 * K.Q) * (3 * ((K.Q : ℝ) ^ 8 * K.lam_constant * K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam_constant * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam_constant * K.J) := by
          gcongr
          linarith [h.Q_pow_positive 9]
      _ = (K.Q : ℝ) ^ 11 * K.lam_constant * K.J := by ring
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam_constant * K.J +
      2 * (K.decaying_lambda 60 * K.J)) * K.level.beta_real_definition ≤ K.decaying_lambda 49 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam_constant * K.J +
          2 * (K.decaying_lambda 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam_constant * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.decaying_lambda 49 * K.J := by
          have := h.Q_pos.ne'
          rw [K.sequence_formula]
          field_simp
  have c₃ : K.decaying_lambda 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.decaying_lambda 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.decaying_lambda 60 * K.J := by
      rw [K.sequence_formula, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left left_kernel_of_one_minus_eps.le h.lam_constant_at_least_one
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      h_k_exists (i := 40) (j := 41) (by norm_num), mul_pos (h.pos_constant_q_pow_bounds_2 41) left_kernel_of_one_minus_eps]
  linarith [mul_le_mul_of_nonneg_right hB he]

end step_condition_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
