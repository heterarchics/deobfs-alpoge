import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeta_integral_bounds
import Proofs.trapezoidal_kernel_integral
import Proofs.zeta_series_norm_bounds

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex invariant_function_structure.Core

private lemma closed_form_of_at_neg_n_minus_one (y : ℝ) (hy : 2 ≤ y) (n : ℕ) (hn : n ≠ 0) :
    riemann_zeta_partial_integral y (-(n : ℂ) - 1) =
      (((y - 2) - (y - 1) * ((2 : ℝ) ^ n)⁻¹ + (y ^ n)⁻¹) / (((n : ℝ) + 1) * n) : ℝ) := by
  have h0 : -(n : ℂ) - 1 ≠ 0 := by
    have : -(n : ℂ) - 1 = -(((n + 1 : ℕ)) : ℂ) := by push_cast; ring
    rw [this, neg_ne_zero, Nat.cast_ne_zero]
    exact Nat.succ_ne_zero n
  have h1 : -(n : ℂ) - 1 ≠ -1 := by
    intro h
    apply hn
    have : (n : ℂ) = 0 := by linear_combination -h
    exact_mod_cast this
  have e : -(n : ℂ) - 1 + 1 = ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; ring
  rw [zeta_integral_explicit_formula y hy _ h0 h1, e, Complex.cpow_intCast, Complex.cpow_intCast, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast]
  push_cast
  ring

private lemma aux_inv_pow_positive_antitone (u h : ℝ) (hu : 2 ≤ u) (hh : 0 < h) (n : ℕ) :
    ((u + h) ^ n)⁻¹ ≤ (u ^ n)⁻¹ ∧ (u ^ n)⁻¹ - ((u + h) ^ n)⁻¹ ≤ h := by
  have hu0 : 0 < u := by linarith
  have u_degree_bound : 0 < u + h := by linarith
  have hP : 0 < u ^ n := pow_pos hu0 n
  have hQ : 0 < (u + h) ^ n := pow_pos u_degree_bound n
  refine ⟨inv_anti₀ hP (pow_le_pow_left₀ hu0.le (by linarith) n), ?_⟩
  have ht : (-2 : ℝ) ≤ -h / (u + h) := by
    have : h / (u + h) ≤ 1 := (div_le_one u_degree_bound).mpr (by linarith)
    rw [neg_div]; linarith
  have hb := one_add_mul_le_pow ht n
  have e : 1 + -h / (u + h) = u / (u + h) := by field_simp; ring
  rw [e, div_pow, le_div_iff₀ hQ] at hb
  have h_remaining_assumption : (n : ℝ) ≤ u ^ n := by
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h2.trans (pow_le_pow_left₀ (by norm_num) hu n)
  rw [inv_sub_inv hP.ne' hQ.ne', div_le_iff₀ (mul_pos hP hQ)]
  have key : (n : ℝ) * h * (u + h) ^ n / (u + h) ≤ h * (u ^ n * (u + h) ^ n) := by
    rw [div_le_iff₀ u_degree_bound]
    have h3 := mul_le_mul_of_nonneg_right h_remaining_assumption (mul_pos hh hQ).le
    have h4 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ u + h by linarith)
      (mul_pos (mul_pos hh hP) hQ).le
    nlinarith [h3, h4]
  have expand : (1 + (n : ℝ) * (-h / (u + h))) * (u + h) ^ n
      = (u + h) ^ n - (n : ℝ) * h * (u + h) ^ n / (u + h) := by ring
  linarith [hb, key, expand]

private lemma difference_quotient_bound_zeta_zero_counting_bounds (u h d a p q : ℝ) (hh : 0 < h) (hd : 0 < d) (ha0 : 0 ≤ a)
    (imaginary_part_inequality : a ≤ 1) (hpq : p ≤ q) (hqp : q - p ≤ h) :
    |(((u + h) - 2 - ((u + h) - 1) * a + p) / d - (u - 2 - (u - 1) * a + q) / d) / h| ≤
      1 / d := by
  rw [div_sub_div_same, div_div, abs_div, abs_of_pos (mul_pos hd hh),
    div_le_div_iff₀ (mul_pos hd hh) hd]
  have e1 := mul_nonneg hh.le ha0
  have e2 : h * a ≤ h := mul_le_of_le_one_right hh.le imaginary_part_inequality
  have hN : |((u + h) - 2 - ((u + h) - 1) * a + p) - (u - 2 - (u - 1) * a + q)| ≤ h := by
    rw [abs_le]; constructor <;> nlinarith
  nlinarith [abs_nonneg (((u + h) - 2 - ((u + h) - 1) * a + p) - (u - 2 - (u - 1) * a + q))]

private lemma lipschitz_bound_zeta_zero_counting_bounds (u h : ℝ) (hu : 2 ≤ u) (hh : 0 < h) (n : ℕ)
    (hn : n ≠ 0) :
    ‖(riemann_zeta_partial_integral (u + h) (-(n : ℂ) - 1) - riemann_zeta_partial_integral u (-(n : ℂ) - 1)) / h‖ ≤
      1 / (((n : ℝ) + 1) * n) := by
  rw [closed_form_of_at_neg_n_minus_one (u + h) (by linarith) n hn, closed_form_of_at_neg_n_minus_one u hu n hn,
    ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨h1, h2⟩ := aux_inv_pow_positive_antitone u h hu hh n
  exact difference_quotient_bound_zeta_zero_counting_bounds u h _ _ _ _ hh (mul_pos (by positivity) hn') (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) h1 h2

private lemma summable_even_indexed (y : ℝ) (hy : 2 ≤ y) :
    Summable (fun k : ℕ => riemann_zeta_partial_integral y (-(2 * (k : ℂ)))) := by
  have := (lseries_perron_resolvent.summable_norm_even_complex_terms y hy 0 (by norm_num)).of_norm
  simpa using this

private lemma summable_odd_indexed (y : ℝ) (hy : 2 ≤ y) :
    Summable (fun k : ℕ => riemann_zeta_partial_integral y (-(2 * (k : ℂ) + 1))) := by
  have := (lseries_perron_resolvent.summable_norm_even_complex_terms y hy 1 le_rfl).of_norm
  simpa using this

private lemma tsum_norm_bound_by_pi_sq_over_six (g : ℕ → ℂ) (c a : ℝ) (h0 : ‖g 0‖ ≤ c)
    (hk : ∀ j : ℕ, ‖g (j + 1)‖ ≤ a * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) :
    ‖∑' k, g k‖ ≤ c + a * (Real.pi ^ 2 / 6) := by
  have hMs : HasSum (fun k : ℕ => (if k = 0 then c else 0) + a * (1 / (k : ℝ) ^ 2))
      (c + a * (Real.pi ^ 2 / 6)) :=
    (hasSum_ite_eq 0 c).add (hasSum_zeta_two.mul_left a)
  have hle : ∀ k : ℕ, ‖g k‖ ≤ (if k = 0 then c else 0) + a * (1 / (k : ℝ) ^ 2) := by
    intro k
    cases k with
    | zero => simpa using h0
    | succ j => simpa only [Nat.add_one_ne_zero, ↓reduceIte, zero_add] using hk j
  have hs : Summable (fun k => ‖g k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hMs.summable
  exact (norm_tsum_le_tsum_norm hs).trans (hasSum_le hle hs.hasSum hMs)

private lemma log_difference_bounds (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) :
    x * (Real.log (x + h) - Real.log x) ≤ h ∧
      h ≤ (x + h) * (Real.log (x + h) - Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x + h := by linarith
  constructor
  · have complexification_tensor_lift_2 : Real.log (x + h) - Real.log x ≤ h / x := by
      rw [← Real.log_div hxh.ne' hx0.ne']
      have h5 := Real.log_le_sub_one_of_pos (div_pos hxh hx0)
      have reduction_coordinate_height_dichotomy : (x + h) / x - 1 = h / x := by field_simp; ring
      linarith
    calc x * (Real.log (x + h) - Real.log x) ≤ x * (h / x) :=
          mul_le_mul_of_nonneg_left complexification_tensor_lift_2 hx0.le
      _ = h := by field_simp
  · have hL2 : Real.log x - Real.log (x + h) ≤ x / (x + h) - 1 := by
      rw [← Real.log_div hx0.ne' hxh.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hx0 hxh)
    have h7 := mul_le_mul_of_nonneg_left hL2 hxh.le
    have e : (x + h) * (x / (x + h) - 1) = -h := by field_simp; ring
    have e2 : (x + h) * (Real.log (x + h) - Real.log x) =
        -((x + h) * (Real.log x - Real.log (x + h))) := by ring
    linarith

private lemma even_series_difference_quotient_bound (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) :
    ‖(∑' k : ℕ, riemann_zeta_partial_integral (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ)))) / h‖ ≤
      Real.log (x + h) + 1 := by
  have hu0 : 2 ≤ x + h := by linarith
  rw [← (summable_even_indexed (x + h) hu0).tsum_sub (summable_even_indexed x hx), ← tsum_div_const]
  refine (tsum_norm_bound_by_pi_sq_over_six _ (Real.log (x + h) + 1 - 2 * Real.log 2) (1 / 2) ?_ ?_).trans ?_
  · beta_reduce
    simp only [Nat.cast_zero, mul_zero, neg_zero]
    rw [lseries_perron_resolvent.at_zero_lseries_perron_resolvent (x + h) hu0, lseries_perron_resolvent.at_zero_lseries_perron_resolvent x hx, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hA, hB⟩ := log_difference_bounds x h hx hh
    have linear_le_tower : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h_log_two : Real.log 2 ≤ Real.log (x + h) := Real.log_le_log (by norm_num) hu0
    have l_ne_one : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have e1 := mul_le_mul_of_nonneg_left linear_le_tower hh.le
    have e2 := mul_le_mul_of_nonneg_left l_ne_one hh.le
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_left h_log_two hh.le
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
    constructor <;> nlinarith
  · intro j
    beta_reduce
    have e : -(2 * (((j + 1 : ℕ) : ℂ))) = -(((2 * j + 1 : ℕ) : ℂ)) - 1 := by push_cast; ring
    rw [e]
    refine (lipschitz_bound_zeta_zero_counting_bounds x h hx hh _ (by omega)).trans ?_
    rw [show (1 : ℝ) / 2 * (1 / (((j + 1 : ℕ)) : ℝ) ^ 2) = 1 / (2 * (((j + 1 : ℕ)) : ℝ) ^ 2) by
      ring]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [sq_nonneg (j : ℝ), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · nlinarith [Real.pi_pos, Real.pi_lt_d2, Real.log_two_gt_d9]

private lemma diff_quotient_bound_odd_lattice_sum (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) :
    ‖(∑' k : ℕ, riemann_zeta_partial_integral (x + h) (-(2 * (k : ℂ) + 1)) - ∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ) + 1))) / h‖ ≤
      3 / 2 := by
  have hu0 : 2 ≤ x + h := by linarith
  rw [← (summable_odd_indexed (x + h) hu0).tsum_sub (summable_odd_indexed x hx), ← tsum_div_const]
  refine (tsum_norm_bound_by_pi_sq_over_six _ (Real.log 2) (1 / 4) ?_ ?_).trans ?_
  · beta_reduce
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [lseries_perron_resolvent.at_neg_one_x (x + h) hu0, lseries_perron_resolvent.at_neg_one_x x hx, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hA, _⟩ := log_difference_bounds x h hx hh
    have l_pos : Real.log x ≤ Real.log (x + h) := Real.log_le_log (by linarith) (by linarith)
    have linear_le_tower := Real.log_two_gt_d9
    have e1 := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr l_pos)
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
    constructor <;> nlinarith
  · intro j
    beta_reduce
    have e : -(2 * (((j + 1 : ℕ) : ℂ)) + 1) = -(((2 * j + 2 : ℕ) : ℂ)) - 1 := by
      push_cast; ring
    rw [e]
    refine (lipschitz_bound_zeta_zero_counting_bounds x h hx hh _ (by omega)).trans ?_
    rw [show (1 : ℝ) / 4 * (1 / (((j + 1 : ℕ)) : ℝ) ^ 2) = 1 / (4 * (((j + 1 : ℕ)) : ℝ) ^ 2) by
      ring]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [sq_nonneg (j : ℝ), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · nlinarith [Real.pi_pos, Real.pi_lt_d2, Real.log_two_lt_d9]

theorem even_lattice_sum_difference_bound (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖∑' k : ℕ, Core.riemann_zeta_partial_integral y (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.riemann_zeta_partial_integral x (-(2 * (k : ℂ)))‖ ≤
      (y - x) * (Real.log y + 1) := by
  obtain ⟨h, rfl⟩ : ∃ h, y = x + h := ⟨y - x, by ring⟩
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  rcases height_bound_with_discriminant_height_and_lattice_definitions.eq_or_lt with h0 | hh
  · subst h0; simp
  · have key := even_series_difference_quotient_bound x h hx hh
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, div_le_iff₀ hh] at key
    rw [show x + h - x = h by ring]
    linarith

theorem odd_lattice_sum_difference_bound (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖∑' k : ℕ, Core.riemann_zeta_partial_integral y (-(2 * (k : ℂ) + 1)) - ∑' k : ℕ, Core.riemann_zeta_partial_integral x (-(2 * (k : ℂ) + 1))‖ ≤
      3 / 2 * (y - x) := by
  obtain ⟨h, rfl⟩ : ∃ h, y = x + h := ⟨y - x, by ring⟩
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  rcases height_bound_with_discriminant_height_and_lattice_definitions.eq_or_lt with h0 | hh
  · subst h0; simp
  · have key := diff_quotient_bound_odd_lattice_sum x h hx hh
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, div_le_iff₀ hh] at key
    rw [show x + h - x = h by ring]
    linarith

end zeta_zero_counting_bounds
end invariant_function_structure
