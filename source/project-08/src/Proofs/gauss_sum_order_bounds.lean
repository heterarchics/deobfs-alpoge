module

public import Mathlib

@[expose] public section

namespace valuation_height_bounds_4

private lemma linear_map_vanishes_on_poly {p : ℕ} [Fact p.Prime] {F : ℤ} (hF : (F : ZMod p) = 0) (h0 : 0 ≤ F)
    (hlt : 16 * F ≤ 5 * p) : F = 0 := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdvd : (p : ℤ) ∣ F := (ZMod.intCast_zmod_eq_zero_iff_dvd F p).1 hF
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt h0 (by linarith) hdvd

private lemma sq_le_fourth_pow (x : ℤ) : x ^ 2 ≤ x ^ 4 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have : 0 < x ^ 2 := by positivity
    nlinarith

private lemma low_order_element_satisfies_cyclotomic {p : ℕ} [Fact p.Prime] {a : ZMod p} (imaginary_part_inequality : a ≠ 1) (main_implication_one_holds_number_theoretic_transfer : a ≠ -1)
    (hn : ∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) :
    a ^ 2 + 1 = 0 ∨ a ^ 2 + a + 1 = 0 ∨ a ^ 2 - a + 1 = 0 ∨ a ^ 4 + 1 = 0 ∨
      a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = 0 ∨ a ^ 4 - a ^ 3 + a ^ 2 - a + 1 = 0 := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.2 imaginary_part_inequality
  have h2 : a + 1 ≠ 0 := by
    intro h; exact main_implication_one_holds_number_theoretic_transfer (eq_neg_of_add_eq_zero_left h)
  obtain ⟨n, hn, h⟩ := hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨hn1, filtration_weight⟩ := hn
  interval_cases n
  · rcases h with h | h
    · exact absurd (by rw [pow_one] at h; exact h) imaginary_part_inequality
    · exact absurd (by rw [pow_one] at h; exact h) main_implication_one_holds_number_theoretic_transfer
  · rcases h with h | h
    · have : (a - 1) * (a + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h1
      · exact absurd h' h2
    · left; linear_combination h
  · rcases h with h | h
    · have : (a - 1) * (a ^ 2 + a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h1))
    · have : (a + 1) * (a ^ 2 - a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h2)))
  · rcases h with h | h
    · have : ((a - 1) * (a + 1)) * (a ^ 2 + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' h1
        · exact absurd h'' h2
      · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h))))
  · rcases h with h | h
    · have : (a - 1) * (a ^ 4 + a ^ 3 + a ^ 2 + a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h1)))))
    · have : (a + 1) * (a ^ 4 - a ^ 3 + a ^ 2 - a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((mul_eq_zero.1 this).resolve_left h2)))))

theorem small_rep_of_low_order_element_is_zero (p : ℕ) [Fact p.Prime] (a : ZMod p) (imaginary_part_inequality : a ≠ 1)
    (main_implication_one_holds_number_theoretic_transfer : a ≠ -1) (hn : ∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) (d d' : ℤ)
    (hd : (d : ZMod p) = a * d') (h1 : 16 * d ^ 4 ≤ p) (h2 : 16 * d' ^ 4 ≤ p) :
    d = 0 ∧ d' = 0 := by
  have hsq := sq_le_fourth_pow d
  have hsq_sum := sq_le_fourth_pow d'
  have e2 := sq_nonneg (d ^ 2 - d' ^ 2)
  have eval_rename_sum_inr_eq_aeval_map := sq_nonneg (d + d')
  have bounded_rational_projection_from_linear_map := sq_nonneg (d - d')
  rcases low_order_element_satisfies_cyclotomic imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer hn with h | h | h | h | h | h
  · have hF : (((d ^ 2 + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := linear_map_vanishes_on_poly hF (by positivity) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 2 + d * d' + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := linear_map_vanishes_on_poly hF (by nlinarith) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 2 - d * d' + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := linear_map_vanishes_on_poly hF (by nlinarith) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 4 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have := linear_map_vanishes_on_poly hF (by positivity) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d,
      sq_nonneg d']
  · have hF : (((d ^ 4 + d ^ 3 * d' + d ^ 2 * d' ^ 2 + d * d' ^ 3 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have hpos : 0 ≤ (d + d') ^ 2 * (d ^ 2 + d' ^ 2) := by positivity
    have := linear_map_vanishes_on_poly hF (by nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2)])
      (by nlinarith [sq_nonneg (d ^ 2 - d * d'), sq_nonneg (d' ^ 2 - d * d'),
        sq_nonneg (d ^ 2 + d * d'), sq_nonneg (d' ^ 2 + d * d')])
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 4 - d ^ 3 * d' + d ^ 2 * d' ^ 2 - d * d' ^ 3 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have hpos : 0 ≤ (d - d') ^ 2 * (d ^ 2 + d' ^ 2) := by positivity
    have := linear_map_vanishes_on_poly hF (by nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2)])
      (by nlinarith [sq_nonneg (d ^ 2 - d * d'), sq_nonneg (d' ^ 2 - d * d'),
        sq_nonneg (d ^ 2 + d * d'), sq_nonneg (d' ^ 2 + d * d')])
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d, sq_nonneg d']

end valuation_height_bounds_4
