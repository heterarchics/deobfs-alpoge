module
public import Proofs.diophantine_weierstrass_bound
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private lemma euler_phi_positive_via_radical (m : ℕ) : 0 < radical_diophantine_approximation_height_bounds m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma log_bound_n_le_4r {n r : ℕ} (hr : 0 < r) (hn : n ≤ 4 * r) :
    log (n : ℝ) ≤ log 4 + log (r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [← Real.log_mul (by norm_num) hr'.ne']
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn)

private lemma log_bounding_function_three_power (C : ℕ → ℕ) (n : ℕ) :
    log (bounding_function_three_power C n : ℝ) =
      (3 * (C (4 * n + 5) : ℝ) + 14) * log 3 + 2 * log (12 * (n : ℝ) + 18) := by
  unfold bounding_function_three_power
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma log_inequalities_for_bound (n : ℕ) :
    1 < log 3 ∧ log (1152 * π) ≤ 9 * log 2 + 2 * log 3 ∧
      log 2 + 2 * log 3 ≤ log (12 * (n : ℝ) + 18) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  · have h : log (1152 * π) ≤ log ((2 : ℝ) ^ 9 * 3 ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.pi_le_four])
    have e : log ((2 : ℝ) ^ 9 * 3 ^ 2) = 9 * log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    rwa [e] at h
  · have h : log ((2 : ℝ) * 3 ^ 2) ≤ log (12 * (n : ℝ) + 18) :=
      Real.log_le_log (by positivity) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith)
    have e : log ((2 : ℝ) * 3 ^ 2) = log 2 + 2 * log 3 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rwa [e] at h

theorem diophantine_implies_effective_bound_valuation_height_bounds_5_2 : diophantine_implies_effective_bound_valuation_height_bounds_5_3 := by
  intro hH C hC n a b c ha hb hab habc
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hη]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_eta_pos : 0 < η := by rw [hη]; positivity
  have eta_le_one_2 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  obtain ⟨W, hΔ, exists_orthogonal_nilpotent_element, hN, hc⟩ := hH η h_eta_pos a b c ha hb hab habc
  have hh := hC (4 * n + 5) W hΔ exists_orthogonal_nilpotent_element
  have v_le_bound_expr : (2 + η) * (1 / 2 + 1 / (((4 * n + 5 : ℕ) : ℝ) + 1)) = 1 + η := by
    rw [hη]
    push_cast
    field_simp
    ring
  have hε : η / (6 * (2 + η)) = 1 / (12 * (n : ℝ) + 18) := by
    rw [hη]
    field_simp
    ring
  have log_eta_identity : log (η / (6 * (2 + η))) = -log (12 * (n : ℝ) + 18) := by
    rw [hε, one_div, Real.log_inv]
  rw [log_eta_identity, hε] at hc
  have log_eight_eq : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have h_log_four : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  obtain ⟨h_witness_44, hP, hL⟩ := log_inequalities_for_bound n
  have linear_le_tower := Real.log_two_lt_d9
  have h_log_two := Real.log_two_gt_d9
  have hP0 : 0 ≤ log (1152 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have he0 : 0 ≤ 1 / (12 * (n : ℝ) + 18) := by positivity
  have he1 : 1 / (12 * (n : ℝ) + 18) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set L := log (12 * (n : ℝ) + 18)
  set alg_closure_zmod_p_unitary_approximation_setup := 1 / 2 * log (1152 * π) + 1 / (12 * (n : ℝ) + 18) / 2 - 1 / 2 - 1 / 2 * -L
    with h_rewrite_5
  have h_nonneg_23 : 0 ≤ alg_closure_zmod_p_unitary_approximation_setup := by rw [h_rewrite_5]; linarith
  have h_scaled_bound_9 : (2 + η) * alg_closure_zmod_p_unitary_approximation_setup ≤ 3 * alg_closure_zmod_p_unitary_approximation_setup := mul_le_mul_of_nonneg_right (by linarith) h_nonneg_23
  have h_c_nonneg : (0 : ℝ) ≤ C (4 * n + 5) := (C (4 * n + 5)).cast_nonneg
  have index_membership : (2 + η) * (C (4 * n + 5) : ℝ) ≤ 3 * (C (4 * n + 5) : ℝ) * log 3 := by
    nlinarith
  have h1 : (2 + η) * integral_height_integer_curve W ≤
      (1 + η) * log (curve_radical_bound W : ℝ) + (2 + η) * (C (4 * n + 5) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ 2 + η)
    rw [mul_add, ← mul_assoc, v_le_bound_expr] at this
    exact this
  have log_bound_3 := log_bound_n_le_4r (euler_phi_positive_via_radical (a * b * c)) hN
  have h2 : (1 + η) * log (curve_radical_bound W : ℝ) ≤
      (1 + η) * (log 4 + log (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ)) :=
    mul_le_mul_of_nonneg_left log_bound_3 (by linarith)
  have h4 : (1 + η) * log (4 : ℝ) ≤ 2 * log 4 :=
    mul_le_mul_of_nonneg_right (by linarith) (by rw [h_log_four]; linarith)
  have delta_bound_hypothesis : (0 : ℝ) < radical_diophantine_approximation_height_bounds (a * b * c) := by exact_mod_cast euler_phi_positive_via_radical _
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hK : (0 : ℝ) < (bounding_function_three_power C n : ℝ) := by
    unfold bounding_function_three_power
    positivity
  have log_bound_2 : log (c : ℝ) ≤ log (bounding_function_three_power C n : ℝ) +
      log (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ) * (1 + η) := by
    rw [log_bounding_function_three_power]
    nlinarith
  rw [Real.rpow_def_of_pos delta_bound_hypothesis]
  calc (c : ℝ) = exp (log c) := (Real.exp_log hcpos).symm
    _ ≤ exp (log (bounding_function_three_power C n : ℝ) + log (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ) * (1 + η)) :=
      Real.exp_le_exp.mpr log_bound_2
    _ = (bounding_function_three_power C n : ℝ) * exp (log (radical_diophantine_approximation_height_bounds (a * b * c) : ℝ) * (1 + η)) := by
      rw [Real.exp_add, Real.exp_log hK]

end valuation_height_bounds_4
