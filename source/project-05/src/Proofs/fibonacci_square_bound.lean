module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private lemma fib_double_step_identity (m : ℕ) :
    2 * (Nat.fib (m + 2) : ℤ) - Nat.fib (m + 1) = ((Nat.fib (m + 1) + 2 * Nat.fib m : ℕ) : ℤ) := by
  rw [Nat.fib_add_two]
  push_cast
  ring

private lemma fibonacci_bound_inequality (delta_bound_hypothesis : radical_submultiplicative_properties) {L F : ℕ} (hL : 0 < L) :
    radical_diophantine_approximation_height_bounds ((L * F * 2) ^ 2 * 5) ≤ 10 * L * radical_diophantine_approximation_height_bounds F := by
  obtain ⟨hmul, house_pow_le_pow_house, hle, -⟩ := delta_bound_hypothesis
  calc radical_diophantine_approximation_height_bounds ((L * F * 2) ^ 2 * 5) ≤ radical_diophantine_approximation_height_bounds ((L * F * 2) ^ 2) * radical_diophantine_approximation_height_bounds 5 := hmul _ _
    _ = radical_diophantine_approximation_height_bounds (L * F * 2) * radical_diophantine_approximation_height_bounds 5 := by rw [house_pow_le_pow_house _ 2 two_pos]
    _ ≤ radical_diophantine_approximation_height_bounds L * radical_diophantine_approximation_height_bounds F * radical_diophantine_approximation_height_bounds 2 * radical_diophantine_approximation_height_bounds 5 := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ L * radical_diophantine_approximation_height_bounds F * 2 * 5 := by
        gcongr
        exacts [hle L hL, hle 2 two_pos, hle 5 (by norm_num)]
    _ = 10 * L * radical_diophantine_approximation_height_bounds F := by ring

theorem positive_epsilon_implies_fibonacci_square_bound : prop_positive_epsilon_implies_conclusion_h := by
  intro delta_bound_hypothesis h_extra_5 ε K hε hK n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set F := Nat.fib (m + 1)
  set L := Nat.fib (m + 1) + 2 * Nat.fib m
  have hF : 0 < F := Nat.fib_pos.2 (Nat.succ_pos m)
  have hL : 0 < L := by omega
  have pade_approx_main : L ≤ 3 * F := by
    have := Nat.fib_le_fib_succ (n := m)
    omega
  have fiber_product_construction : (L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2) + -(4 * (-1) ^ (m + 1)) = 0 := by
    have := h_extra_5 (m + 1)
    rw [fib_double_step_identity] at this
    linear_combination this
  have hb : -(5 * (F : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hc : -(4 * (-1 : ℤ) ^ (m + 1)) ≠ 0 := by simp
  have hbound := hK _ _ _ fiber_product_construction (by positivity) hb hc
  set g := Int.gcd ((L : ℤ) ^ 2) (-(5 * (F : ℤ) ^ 2))
  have alg_elem_in_bot_over_alg_closed : (g : ℤ) ∣ -(4 * (-1) ^ (m + 1)) := by
    have : -(4 * (-1 : ℤ) ^ (m + 1)) = -((L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2)) := by linarith
    rw [this]
    exact (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)).neg_right
  have h_g4_le_a : g ≤ 4 := by
    have := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.2 alg_elem_in_bot_over_alg_closed)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  set q := (L : ℤ) ^ 2 / g * (-(5 * (F : ℤ) ^ 2) / g) * (-(4 * (-1) ^ (m + 1)) / g)
  have hrq : def_abs_int_to_nat q ≤ 30 * F * radical_diophantine_approximation_height_bounds F := by
    have hq : q ∣ (((L * F * 2) ^ 2 * 5 : ℕ) : ℤ) * (-1) ^ (m + 1) := by
      have ha : (g : ℤ) ∣ (L : ℤ) ^ 2 := Int.gcd_dvd_left _ _
      have hb' : (g : ℤ) ∣ -(5 * (F : ℤ) ^ 2) := Int.gcd_dvd_right _ _
      have h := mul_dvd_mul (mul_dvd_mul (Int.ediv_dvd_of_dvd ha) (Int.ediv_dvd_of_dvd hb'))
        (Int.ediv_dvd_of_dvd alg_elem_in_bot_over_alg_closed)
      convert h using 1
      push_cast
      ring
    have h_rat_between : q.natAbs ∣ (L * F * 2) ^ 2 * 5 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hq
    calc def_abs_int_to_nat q = radical_diophantine_approximation_height_bounds q.natAbs := rfl
      _ ≤ radical_diophantine_approximation_height_bounds ((L * F * 2) ^ 2 * 5) := delta_bound_hypothesis.2.2.2 _ _ h_rat_between (by positivity)
      _ ≤ 10 * L * radical_diophantine_approximation_height_bounds F := fibonacci_bound_inequality delta_bound_hypothesis hL
      _ ≤ 10 * (3 * F) * radical_diophantine_approximation_height_bounds F := by gcongr
      _ = 30 * F * radical_diophantine_approximation_height_bounds F := by ring
  have hmax : (((F : ℤ) ^ 2 : ℤ) : ℝ) ≤
      ((max |(L : ℤ) ^ 2| (max |-(5 * (F : ℤ) ^ 2)| |-(4 * (-1 : ℤ) ^ (m + 1))|) : ℤ) : ℝ) := by
    refine Int.cast_le.2 (le_max_of_le_right (le_max_of_le_left ?_))
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * g * (def_abs_int_to_nat q : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
        (by positivity)) (by positivity)
    have : (0 : ℝ) < (((F : ℤ) ^ 2 : ℤ) : ℝ) := by positivity
    linarith
  calc (F : ℝ) ^ 2 = (((F : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ K * g * (def_abs_int_to_nat q : ℝ) ^ (1 + ε) := hmax.trans hbound
    _ ≤ K * 4 * ((30 * F * radical_diophantine_approximation_height_bounds F : ℕ) : ℝ) ^ (1 + ε) := by
        gcongr
        exact_mod_cast h_g4_le_a
    _ = 4 * K * (30 * (F : ℝ) * radical_diophantine_approximation_height_bounds F) ^ (1 + ε) := by push_cast; ring

end valuation_height_bounds_4
