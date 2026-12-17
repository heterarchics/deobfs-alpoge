module
public import Proofs.coprime_factorization_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

private theorem diophantine_approximation_bound_diophantine_approximation_bounds_3_3 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : height_condition_kappa_alt (aux_param_d_t d t) d (2 + 5 / (6 * ((t : ℝ) + 1))) := by
  unfold height_condition_kappa_alt
  have analytic_approx : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have valuation_subring_integral_2 : (t : ℝ) + 1 ≠ 0 := by linarith
  have h_delta_nonneg_2 : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h_frac_bound : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at h_delta_nonneg_2 h_frac_bound ⊢
  have h_nonneg_expression : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have zero_character_bounded_denominator : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h_deriv_on_ratfunc : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have linear_bound_sq : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [linear_bound_sq, le_div_iff₀ (by positivity)]
    nlinarith
  have exp_nilpotent_intertiner : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have e2_intertwining : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_abs_m_eq : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have pm_intertwining : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) := pow_le_pow_left₀ zero_character_bounded_denominator exp_nilpotent_intertiner _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h_abs_m_eq]; linarith)
      _ ≤ 1 / 2 := e2_intertwining
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : aux_param_d_t d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold aux_param_d_t
    ring
  have hpn : (1 - x) ^ aux_param_d_t d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ aux_param_d_t d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one zero_character_bounded_denominator (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg zero_character_bounded_denominator _) pm_intertwining _
  have moller_column_decomposition : (d : ℝ) * (1 - x) ^ aux_param_d_t d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ aux_param_d_t d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ aux_param_d_t d t * (1 - x) ^ aux_param_d_t d t)
      = ((2 + δ) ^ 2) ^ aux_param_d_t d t * ((d : ℝ) * (1 - x) ^ aux_param_d_t d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ aux_param_d_t d t * 1 := mul_le_mul_of_nonneg_left moller_column_decomposition (by positivity)
    _ = ((2 + δ) ^ 2) ^ aux_param_d_t d t := mul_one _

private theorem algebraic_identity_simplify (d t : ℕ) :
    (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 2 * (1 / (((aux_param_t t : ℕ) : ℝ) + 1)) =
      (d : ℝ) - 2 - 2 * (1 / (2 * ((t : ℝ) + 1))) := by
  unfold aux_param_t
  push_cast
  have hT : (t : ℝ) + 1 ≠ 0 := by positivity
  have hT' : 12 * (t : ℝ) + 11 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem main_theorem_instance_holds : combined_admissibility_conjunction := by
  intro C hT hS
  refine ⟨fun d t hd F hF => ?_, fun d t hd F hF => ?_⟩
  · unfold diophantine_approximation_bound_diophantine_approximation_bounds_3_4
    intro x y hxy kernel_nonzero hC
    have h := hT (aux_param_d_t d t) d (aux_param_t t) (by unfold aux_param_d_t; omega) hd _
      (Or.inl (diophantine_approximation_bound_diophantine_approximation_bounds_3_3 (by omega) t)) F hF x y hxy kernel_nonzero hC
    rw [← algebraic_identity_simplify d t]
    exact h
  · unfold diophantine_bound_with_sieve
    intro S hSp x y hxy kernel_nonzero hC
    have h := hS (aux_param_d_t d t) d (aux_param_t t) (by unfold aux_param_d_t; omega) hd _
      (Or.inl (diophantine_approximation_bound_diophantine_approximation_bounds_3_3 (by omega) t)) F hF S hSp x y hxy kernel_nonzero hC
    rw [← algebraic_identity_simplify d t]
    exact h

end bounded_height_framework.diophantine_approximation_bounds_2
