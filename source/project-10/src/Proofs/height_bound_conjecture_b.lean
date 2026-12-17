module
public import Proofs.conductor_height_conjectures
public import Proofs.l_function_bounds
public import Proofs.frobenius_trace_bounds
public import Proofs.curve_variable_change

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real CongruenceSubgroup

private lemma height_bound_monotone_in_T {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (h : (T : ℝ) ≤ N) : height_bound_expression_valuation_height_bounds_5 ε K T ≤ height_bound_expression_valuation_height_bounds_5 ε K N := by
  unfold height_bound_expression_valuation_height_bounds_5
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := div_nonneg zero_le_one (by linarith)
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  have hb : 0 ≤ K * (36 * (T : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hT _)
  have hle : K * (36 * (T : ℝ)) ^ (1 + ε) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT (by linarith) (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hle he) (by norm_num)

private lemma height_bound_nonneg_valuation_height_bounds_5 {ε K : ℝ} (hK : 1 ≤ K) (T : ℕ) : 0 ≤ height_bound_expression_valuation_height_bounds_5 ε K T := by
  unfold height_bound_expression_valuation_height_bounds_5
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  exact mul_nonneg (by norm_num)
    (Real.rpow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT _)) _)

private lemma weighted_monotone {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (hT : 1 ≤ T) (h_degree_le_n : T ≤ N) :
    10 ^ 18 * (T : ℝ) * (9 + log T) ^ 6 * height_bound_expression_valuation_height_bounds_5 ε K T ^ 2 ≤
      10 ^ 18 * (N : ℝ) * (9 + log N) ^ 6 * height_bound_expression_valuation_height_bounds_5 ε K N ^ 2 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h_scaled_bound_4 : (T : ℝ) ≤ N := by exact_mod_cast h_degree_le_n
  have nonvanishing_log_representation : log (T : ℝ) ≤ log N := Real.log_le_log (by linarith) h_scaled_bound_4
  have h_log_abs_norm : 0 ≤ log (T : ℝ) := Real.log_nonneg hT'
  have hs := height_bound_monotone_in_T hε hε' hK h_scaled_bound_4
  have hs0 := height_bound_nonneg_valuation_height_bounds_5 (ε := ε) hK T
  gcongr

theorem conjecture_b_holds : conjecture_b_implies_lfunction_value_bound := by
  intro h_main_4 term_fedysb h_intro_var_17 ε K hε hε' hK h_abc_inequality W hΔ exists_orthogonal_nilpotent_element N hN
  obtain ⟨L, M, f, c, D, hW, h_le_submodule, hc, hP, hD, h_obtain_mid⟩ :=
    conditional_l_function_bound_proof h_intro_var_17 ε K hε hε' hK h_abc_inequality W hΔ exists_orthogonal_nilpotent_element
  obtain ⟨hN1, h_degree_le_n⟩ := h_main_4 W hΔ exists_orthogonal_nilpotent_element
  have h_meet_step := term_fedysb W hΔ exists_orthogonal_nilpotent_element
  rw [← hN] at hN1 h_degree_le_n h_meet_step
  have hE : hecke_recurrence W (W.baseChange ℚ).LFunction := main_result_56 W hΔ exists_orthogonal_nilpotent_element
  have alt_path_symplectic : curve_radical_bound W ∣ M := conductor_divides_level_valuation_height_bounds_5_2 W M f _ hΔ hE hW.2.2.2.2
  have analytic_approx : 1 ≤ curve_radical_bound W := Nat.pos_of_dvd_of_pos h_degree_le_n hN1
  exact ⟨L, M, f, c, D, hW, h_le_submodule.trans (mul_dvd_mul_left 1728 h_degree_le_n),
    h_meet_step.trans (mul_dvd_mul_left 1728 alt_path_symplectic), hc, hP, hD,
    h_obtain_mid.trans (weighted_monotone hε hε' hK analytic_approx (Nat.le_of_dvd hN1 h_degree_le_n))⟩
end valuation_height_bounds_4
