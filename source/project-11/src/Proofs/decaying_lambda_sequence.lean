import Proofs.schmidt_subspace_theorem

noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant

namespace parameter_data_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : parameter_data_structure d n)

theorem sequence_formula (i : ℕ) : K.decaying_lambda i = K.lam_constant / (K.Q : ℝ) ^ i := rfl

theorem sequence_at_zero : K.decaying_lambda 0 = K.lam_constant := by
  rw [sequence_formula, pow_zero, div_one]

theorem sequence_multiplicative_property (i j : ℕ) :
    K.decaying_lambda i * K.decaying_lambda j = K.decaying_lambda (i + j) * K.lam_constant := by
  simp only [sequence_formula, pow_add]
  ring

theorem sequence_shift_identity (i : ℕ) :
    K.scaled_J_constant * K.decaying_lambda i = K.decaying_lambda (i + 13) * K.J := by
  simp only [sequence_formula, scaled_J_constant, pow_add]
  ring

end parameter_data_structure

namespace parameter_data_structure.parameter_constraints_decaying_lambda_parameters
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : parameter_data_structure d n} (h : K.parameter_constraints_decaying_lambda_parameters)
include h

theorem Q_lower_bound_100 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.q_lower_bound
theorem Q_lower_bound_1 : (1 : ℝ) ≤ K.Q := by linarith [h.Q_lower_bound_100]
theorem Q_pos : (0 : ℝ) < K.Q := by linarith [h.Q_lower_bound_100]
theorem Q_geq_n : (n : ℝ) ≤ K.Q := by exact_mod_cast h.pair_n_le_m_plus_one
theorem Q_pow_positive (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.Q_pos i
theorem Q_pow_ge_one (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.Q_lower_bound_1
theorem Q_pow_monotone {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.Q_lower_bound_1 hij
theorem Q_pow_gap_exceeds_100 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.Q_lower_bound_100 (h.Q_pow_positive i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.Q_pow_monotone hij
theorem Q_pow_gap_exceeds_100_nat {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.Q_pow_gap_exceeds_100 hij
theorem Q_pow_nat_ge_one (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.Q_pow_ge_one i
theorem J_ge_one : 1 ≤ K.J := (h.Q_pow_ge_one 60).trans h.U36_one_plus_U_bound
theorem j_positive : 0 < K.J := one_pos.trans_le h.J_ge_one
theorem lam_constant_at_least_one : 1 ≤ K.lam_constant := (h.Q_pow_ge_one 60).trans h.lambda_bound_2
theorem lam_constant_positive : 0 < K.lam_constant := one_pos.trans_le h.lam_constant_at_least_one
theorem div_Q_pow_anti_le {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.Q_pow_positive j) (h.Q_pow_positive i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.Q_pow_gap_exceeds_100 hij) hx |>.trans_eq' (by ring)
theorem Q_pow_mul_div_cancel (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.Q_pow_positive a).ne'
  have := (h.Q_pow_positive i).ne'
  rw [e, pow_add]
  field_simp
theorem pos_constant_q_pow_bounds_2 (i : ℕ) : 0 < K.decaying_lambda i := div_pos h.lam_constant_positive (h.Q_pow_positive i)
theorem antitone_constant_q_pow_bounds {i j : ℕ} (hij : i ≤ j) : K.decaying_lambda j ≤ K.decaying_lambda i :=
  div_le_div_of_nonneg_left h.lam_constant_positive.le (h.Q_pow_positive i) (h.Q_pow_monotone hij)
theorem gap_exceeds_100 {i j : ℕ} (hij : i < j) :
    100 * K.decaying_lambda j ≤ K.decaying_lambda i :=
  h.div_Q_pow_anti_le h.lam_constant_positive.le hij
theorem Q_pow_mul_cancel {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * K.decaying_lambda j = K.decaying_lambda i :=
  h.Q_pow_mul_div_cancel _ e
theorem Q_mul_succ_constant_q_pow_bounds (i : ℕ) : K.Q * K.decaying_lambda (i + 1) = K.decaying_lambda i := by
  simpa using h.Q_pow_mul_cancel (a := 1) (i := i) rfl
theorem ge_one_bounded {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.decaying_lambda i :=
  ((one_le_div (h.Q_pow_positive 60)).2 h.lambda_bound_2).trans (h.antitone_constant_q_pow_bounds hi)
theorem pos_constant_q_pow_bounds_3 : 0 < K.scaled_J_constant := div_pos h.j_positive (h.Q_pow_positive 13)
theorem q_pow_13_times_eq_J : (K.Q : ℝ) ^ 13 * K.scaled_J_constant = K.J :=
  mul_div_cancel₀ _ (h.Q_pow_positive 13).ne'
theorem level_le_one : K.level.beta_real_definition ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.Q_pow_positive 60)).2 (h.Q_pow_ge_one 60))
theorem level_eta_le_one : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.Q_pow_positive 60)).2 (h.Q_pow_ge_one 60))
theorem D0_pos : 0 < K.D₀ := h.j_positive.trans_le h.low.2.2.1
theorem lattice_mu_nonneg : 0 ≤ K.μ := h.sieve_constant.1.trans h.sieve_constant.2.1
theorem q_pow_20_times_J_le_mu : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.Q_pow_positive 20).le).trans h.sieve_constant.2.2).trans
    (mul_le_of_le_one_left h.lattice_mu_nonneg h.level_eta_le_one)
theorem mu_at_least_one_constant_q_pow_bounds : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.Q_pow_ge_one 20) h.J_ge_one).trans h.q_pow_20_times_J_le_mu
theorem x_lt_card_of_le_q60_mu {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.prime_count_in_range.card :=
  hx.trans_lt h.lemma_nat_inequality
theorem rho_at_least_one : 1 ≤ K.ρ := by exact_mod_cast h.lam_constant_at_least_one.trans h.low.2.2.2
theorem sqrt_kappa_prime_squared_equals_kappa_prime : K.sqrt_kappa_prime ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.kappa_nonneg.trans h.sqrt_three_tau_power_plus_tau_h.2.1)
theorem bounded_by_constant_q_pow_bounds :
    57 / 100 * K.lam_constant ≤ K.sqrt_kappa_prime ∧ K.sqrt_kappa_prime ≤ 64 / 100 * K.lam_constant := by
  have := h.lam_constant_positive
  obtain ⟨h₁, h₂, h₃⟩ := h.sqrt_three_tau_power_plus_tau_h
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem sqrt_kappa_prime_positive : 0 < K.sqrt_kappa_prime :=
  lt_of_lt_of_le (by linarith [h.lam_constant_positive]) h.bounded_by_constant_q_pow_bounds.1
theorem n_kappa_le_bound : n * K.level.κ ≤ 2 / 5 * K.Q * K.lam_constant ^ 2 :=
  calc n * K.level.κ ≤ K.Q * (2 / 5 * K.lam_constant ^ 2) :=
        mul_le_mul h.Q_geq_n (h.sqrt_three_tau_power_plus_tau_h.2.1.trans h.sqrt_three_tau_power_plus_tau_h.2.2) K.level.kappa_nonneg h.Q_pos.le
    _ = _ := by ring
theorem ceil_4_bounds_constant_q_pow_bounds :
    K.decaying_lambda 4 ≤ (⌈K.decaying_lambda 4⌉₊ : ℝ) ∧ (⌈K.decaying_lambda 4⌉₊ : ℝ) ≤ 2 * K.decaying_lambda 4 ∧
      0 < ⌈K.decaying_lambda 4⌉₊ ∧ ⌈K.decaying_lambda 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.pos_constant_q_pow_bounds_2 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.pos_constant_q_pow_bounds_2 4).le, h.ge_one_bounded (i := 4) (by norm_num)]
  · exact ((h.antitone_constant_q_pow_bounds (Nat.zero_le 4)).trans_eq K.sequence_at_zero).trans h.low.2.2.2

end parameter_data_structure.parameter_constraints_decaying_lambda_parameters

end multivariate_polynomial_homogeneous.scale_params
