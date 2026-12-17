import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound

namespace invariant_function_structure
namespace Core
namespace lseries_perron_resolvent

open Complex Filter Topology MeasureTheory

private lemma explicit_formula_lseries_perron_resolvent (x : ℝ) (hx : 2 ≤ x) :
    piecewise_trapezoidal_bump x = fun t => max 0 (min ((x - 2) * (t - 1)) (x - t)) := by
  funext t
  unfold piecewise_trapezoidal_bump
  split_ifs with h1 h2 h3
  · rw [max_eq_left (min_le_of_left_le (show (x - 2) * (t - 1) ≤ 0 by nlinarith))]
  · simp only [not_le] at h1
    rw [min_eq_left (show (x - 2) * (t - 1) ≤ x - t by nlinarith),
      max_eq_right (show (0 : ℝ) ≤ (x - 2) * (t - 1) by nlinarith)]
  · simp only [not_le] at h1 h2
    rw [min_eq_right (show x - t ≤ (x - 2) * (t - 1) by nlinarith),
      max_eq_right (show (0 : ℝ) ≤ x - t by linarith)]
  · simp only [not_le] at h1 h2 h3
    rw [max_eq_left (min_le_of_right_le (show x - t ≤ 0 by linarith))]

theorem continuous_lseries_perron_resolvent (x : ℝ) (hx : 2 ≤ x) : Continuous (piecewise_trapezoidal_bump x) := by
  rw [explicit_formula_lseries_perron_resolvent x hx]
  exact continuous_const.max ((continuous_const.mul (continuous_id.sub continuous_const)).min
    (continuous_const.sub continuous_id))

theorem at_n_equals_x_minus_n (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : piecewise_trapezoidal_bump x n = x - n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold piecewise_trapezoidal_bump
  simp only [show ¬ ((n : ℝ) ≤ 1) by linarith, ↓reduceIte]
  split_ifs with h
  · have : (n : ℝ) = 2 := le_antisymm h h2
    rw [this]; ring
  · rfl

private lemma zero_not_in_uIcc_of_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : (0 : ℝ) ∉ Set.uIcc a b := by
  intro h
  rcases Set.mem_uIcc.mp h with h | h <;> linarith [h.1, h.2]

private lemma complex_pow_succ_factor (t : ℝ) (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * t := by
  have height_of_finite_family_nonneg : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have := cpow_add (s - 1) 1 height_of_finite_family_nonneg
  rw [cpow_one, sub_add_cancel] at this
  exact this

theorem zeta_function_closed_form (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    riemann_zeta_partial_integral x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  have h_coeff_eq_15 : s + 1 ≠ 0 := by
    intro h; apply h₁; linear_combination h
  have hs1 : s - 1 ≠ -1 := by
    intro h; apply h₀; linear_combination h
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have s_comp_c_eq := continuous_lseries_perron_resolvent x hx
  have hint : ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun t : ℝ => ((piecewise_trapezoidal_bump x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) volume a b := by
    intro a b ha hb
    exact (intervalIntegral.intervalIntegrable_cpow (Or.inr (zero_not_in_uIcc_of_pos a b ha hb))).continuousOn_mul
      (continuous_ofReal.comp s_comp_c_eq).continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 1 2 one_pos two_pos)
    (hint 2 x two_pos (by linarith))
  have e1 : (∫ t in (1 : ℝ)..2, ((piecewise_trapezoidal_bump x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
      ∫ t in (1 : ℝ)..2, ((x : ℂ) - 2) * (t : ℂ) ^ s - ((x : ℂ) - 2) * (t : ℂ) ^ (s - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have htp : 0 < t := by linarith [ht.1]
    have hw : piecewise_trapezoidal_bump x t = (x - 2) * (t - 1) := by
      unfold piecewise_trapezoidal_bump
      split_ifs with h1 h2
      · have : t = 1 := le_antisymm h1 ht.1
        rw [this]; ring
      · rfl
      all_goals exact absurd ht.2 h2
    simp only
    rw [hw, complex_pow_succ_factor t htp s]
    push_cast; ring
  have e2 : (∫ t in (2 : ℝ)..x, ((piecewise_trapezoidal_bump x t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
      ∫ t in (2 : ℝ)..x, (x : ℂ) * (t : ℂ) ^ (s - 1) - (t : ℂ) ^ s := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htp : 0 < t := by linarith [ht.1]
    have hw : piecewise_trapezoidal_bump x t = x - t := by
      unfold piecewise_trapezoidal_bump
      simp only [show ¬ (t ≤ 1) by linarith [ht.1], ↓reduceIte]
      split_ifs with h2 h3
      · have : t = 2 := le_antisymm h2 ht.1
        rw [this]; ring
      · rfl
      · exact absurd ht.2 h3
    simp only
    rw [hw, complex_pow_succ_factor t htp s]
    push_cast; ring
  have h_pow_ne_zero_6 := zero_not_in_uIcc_of_pos 1 2 one_pos two_pos
  have not_in_interval := zero_not_in_uIcc_of_pos 2 x two_pos (by linarith)
  have hI1 : (∫ t in (1 : ℝ)..2, ((x : ℂ) - 2) * (t : ℂ) ^ s - ((x : ℂ) - 2) * (t : ℂ) ^ (s - 1)) =
      ((x : ℂ) - 2) * (((2 : ℂ) ^ (s + 1) - 1) / (s + 1) - ((2 : ℂ) ^ s - 1) / s) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cpow (Or.inr ⟨h₁, h_pow_ne_zero_6⟩),
      integral_cpow (Or.inr ⟨hs1, h_pow_ne_zero_6⟩)]
    · simp only [sub_add_cancel, ofReal_one, one_cpow]
      push_cast; ring
    · exact (intervalIntegral.intervalIntegrable_cpow (Or.inr h_pow_ne_zero_6)).const_mul _
    · exact (intervalIntegral.intervalIntegrable_cpow (Or.inr h_pow_ne_zero_6)).const_mul _
  have hI2 : (∫ t in (2 : ℝ)..x, (x : ℂ) * (t : ℂ) ^ (s - 1) - (t : ℂ) ^ s) =
      (x : ℂ) * (((x : ℂ) ^ s - (2 : ℂ) ^ s) / s) - ((x : ℂ) ^ (s + 1) - (2 : ℂ) ^ (s + 1)) / (s + 1) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      integral_cpow (Or.inr ⟨hs1, not_in_interval⟩), integral_cpow (Or.inr ⟨h₁, not_in_interval⟩)]
    · simp only [sub_add_cancel]
      push_cast; ring
    · exact (intervalIntegral.intervalIntegrable_cpow (Or.inr not_in_interval)).const_mul _
    · exact intervalIntegral.intervalIntegrable_cpow (Or.inr not_in_interval)
  have h2s : (2 : ℂ) ^ (s + 1) = 2 * (2 : ℂ) ^ s := by
    rw [cpow_add _ _ two_ne_zero, cpow_one]; ring
  have hxs : (x : ℂ) ^ (s + 1) = x * (x : ℂ) ^ s := by
    rw [cpow_add _ _ hx0, cpow_one]; ring
  unfold riemann_zeta_partial_integral
  rw [← hsplit, e1, e2, hI1, hI2, h2s, hxs]
  field_simp
  ring

end lseries_perron_resolvent
end Core
end invariant_function_structure
