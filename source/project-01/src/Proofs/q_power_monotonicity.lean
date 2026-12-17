import Proofs.sieve_data_descent

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions.growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence
open entropy_decomposition_determinant

variable {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (h : K.parameter_constraints_scaled_element_existence)
include h

theorem q_at_least_100 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.q_lower_bound
theorem q_at_least_one : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.q_at_least_100
theorem q_positive : (0 : ℝ) < K.Q := one_pos.trans_le h.q_at_least_one
theorem n_le_q : (n : ℝ) ≤ K.Q := by exact_mod_cast h.pair_n_le_m_plus_one
theorem q_pow_pos (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.q_positive i
theorem q_pow_ge_one (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.q_at_least_one
theorem q_pow_monotone {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j := pow_le_pow_right₀ h.q_at_least_one hij
theorem hundred_q_pow_i_le_q_pow_j {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i := mul_le_mul_of_nonneg_right h.q_at_least_100 (h.q_pow_pos i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.q_pow_monotone hij
theorem hundred_q_pow_i_le_q_pow_j_nat {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by exact_mod_cast h.hundred_q_pow_i_le_q_pow_j hij
theorem q_pow_ge_one_nat (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.q_pow_ge_one i
theorem j_at_least_one : 1 ≤ K.J := (h.q_pow_ge_one 60).trans h.U36_one_plus_U_bound
theorem j_positive : 0 < K.J := one_pos.trans_le h.j_at_least_one
theorem lam_ge_one_parameter_bounds_inequalities : 1 ≤ K.lam := (h.q_pow_ge_one 60).trans h.group_order_times_T_power_bound
theorem lam_pos_parameter_bounds_inequalities : 0 < K.lam := one_pos.trans_le h.lam_ge_one_parameter_bounds_inequalities
theorem scaled_power_inequality_parameter_bounds_inequalities {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.q_pow_pos j) (h.q_pow_pos i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.hundred_q_pow_i_le_q_pow_j hij) hx
theorem power_shift_identity (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.q_pow_pos a).ne'
  have h₂ := (h.q_pow_pos i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem w_def_as_lam_over_Q_pow (i : ℕ) : K.scaled_lambda i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem zero_index_equals_lambda : K.scaled_lambda 0 = K.lam := by rw [w_def_as_lam_over_Q_pow, pow_zero, div_one]
theorem w_pos (i : ℕ) : 0 < K.scaled_lambda i := div_pos h.lam_pos_parameter_bounds_inequalities (h.q_pow_pos i)
theorem w_antitone {i j : ℕ} (hij : i ≤ j) : K.scaled_lambda j ≤ K.scaled_lambda i :=
  div_le_div_of_nonneg_left h.lam_pos_parameter_bounds_inequalities.le (h.q_pow_pos i) (h.q_pow_monotone hij)
theorem w_strict_shrink {i j : ℕ} (hij : i < j) : 100 * K.scaled_lambda j ≤ K.scaled_lambda i := h.scaled_power_inequality_parameter_bounds_inequalities h.lam_pos_parameter_bounds_inequalities.le hij
theorem w_power_shift {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.scaled_lambda j = K.scaled_lambda i := h.power_shift_identity _ e
theorem w_recurrence (i : ℕ) : K.Q * K.scaled_lambda (i + 1) = K.scaled_lambda i := by simpa using h.w_power_shift (a := 1) (i := i) rfl
omit h in
theorem w_product_formula (i j : ℕ) : K.scaled_lambda i * K.scaled_lambda j = K.scaled_lambda (i + j) * K.lam := by
  simp only [w_def_as_lam_over_Q_pow, pow_add]
  ring
theorem w_ge_one_bounded {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.scaled_lambda i :=
  le_trans ((one_le_div (h.q_pow_pos 60)).2 h.group_order_times_T_power_bound) (h.w_antitone hi)
theorem L_pos : 0 < K.L := div_pos h.j_positive (h.q_pow_pos 13)
theorem q_pow_thirteen_times_l_equals_j : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.q_pow_pos 13).ne'
omit h in
theorem L_w_shift_by_13 (i : ℕ) : K.L * K.scaled_lambda i = K.scaled_lambda (i + 13) * K.J := by
  simp only [w_def_as_lam_over_Q_pow, growth_data_sorting_network_permutation_bounds.L, pow_add]
  ring
theorem measurable_matrix_transpose_bound_by_one : K.S.sqrt_eight_lambda_eta ≤ 1 := h.tr.1.trans ((div_le_one (h.q_pow_pos 60)).2 (h.q_pow_ge_one 60))
theorem eta_le_one : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.q_pow_pos 60)).2 (h.q_pow_ge_one 60))
theorem D0_pos : 0 < K.D₀ := h.j_positive.trans_le h.low.2.2.1
theorem twelve_times_sum_over_eta_le_mu : K.S.sieve_constant ≤ K.μ := (le_mul_of_one_le_left h.sieve_constant.1 (h.q_pow_ge_one 20)).trans h.sieve_constant.2.1
theorem mu_one_nonneg_parameter_bounds_inequalities : 0 ≤ K.μ := h.sieve_constant.1.trans h.twelve_times_sum_over_eta_le_mu
theorem Q_pow20_D0_le_eta_mu : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.D0_pos.le (h.lam_ge_one_parameter_bounds_inequalities.trans h.low.2.2.2)) (h.q_pow_pos 20).le).trans
    h.sieve_constant.2.2
theorem Q_pow20_J_le_mu : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.q_pow_pos 20).le).trans h.Q_pow20_D0_le_eta_mu).trans
    (mul_le_of_le_one_left h.mu_one_nonneg_parameter_bounds_inequalities h.eta_le_one)
theorem mu_ge_one : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.q_pow_ge_one 20) h.j_at_least_one).trans h.Q_pow20_J_le_mu
theorem x_lt_card {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.lemma_nat_inequality
theorem rho_ge_one : 1 ≤ K.ρ := by exact_mod_cast h.lam_ge_one_parameter_bounds_inequalities.trans h.low.2.2.2
omit h in
theorem sig_squared_equals_kappa : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.kappa_nonneg
theorem sig_bounded_by_lam_parameter_bounds_inequalities : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lam_pos_parameter_bounds_inequalities
  obtain ⟨h₁, h₂⟩ := h.sum_lo_sq_times
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem sig_pos : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lam_pos_parameter_bounds_inequalities]) h.sig_bounded_by_lam_parameter_bounds_inequalities.1
theorem n_kappa_le_Q_lam_sq : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.n_le_q h.sum_lo_sq_times.2 K.S.kappa_nonneg h.q_positive.le
    _ = _ := by ring
theorem ceil_4_bounds_parameter_bounds_inequalities : K.scaled_lambda 4 ≤ (⌈K.scaled_lambda 4⌉₊ : ℝ) ∧ (⌈K.scaled_lambda 4⌉₊ : ℝ) ≤ 2 * K.scaled_lambda 4 ∧ 0 < ⌈K.scaled_lambda 4⌉₊ ∧ ⌈K.scaled_lambda 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.w_pos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.w_pos 4).le, h.w_ge_one_bounded (i := 4) (by norm_num)]
  · exact ((h.w_antitone (Nat.zero_le 4)).trans_eq zero_index_equals_lambda).trans h.low.2.2.2

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions.growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence
