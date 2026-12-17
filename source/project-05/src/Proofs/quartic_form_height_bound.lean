module
public import Proofs.height_discriminant_bounds_3

@[expose] public section

namespace valuation_height_bounds_4

private theorem monomial_bound_valuation_height_bounds_5 {a b x z H M : ℝ} (c : ℝ) (i j k l : ℕ) (hij : i + j ≤ 5)
    (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H) (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |c * a ^ i * b ^ j * x ^ k * z ^ l| ≤ |c| * (H ^ 5 * M ^ (k + l)) := by
  have hab : |a| ^ i * |b| ^ j ≤ H ^ 5 :=
    calc |a| ^ i * |b| ^ j ≤ H ^ i * H ^ j := by gcongr
      _ = H ^ (i + j) := (pow_add H i j).symm
      _ ≤ H ^ 5 := pow_le_pow_right₀ hH hij
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have hxz : |x| ^ k * |z| ^ l ≤ M ^ (k + l) := by
    rw [pow_add]
    gcongr
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
  calc |c| * |a| ^ i * |b| ^ j * |x| ^ k * |z| ^ l =
        |c| * ((|a| ^ i * |b| ^ j) * (|x| ^ k * |z| ^ l)) := by ring
    _ ≤ |c| * (H ^ 5 * M ^ (k + l)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hab hxz (by positivity) (by positivity)) (abs_nonneg c)

private theorem quartic_form_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤
      12 * (H ^ 5 * M ^ 4) := by
  rw [show x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4 =
      1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2 +
      (-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3 +
      1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4 by ring]
  have h0 : |1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0| ≤ 1 * (H ^ 5 * M ^ 4) :=
    (monomial_bound_valuation_height_bounds_5 (1) 0 0 4 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |(-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2| ≤ 2 * (H ^ 5 * M ^ 4) :=
    (monomial_bound_valuation_height_bounds_5 (-2) 1 0 2 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3| ≤ 8 * (H ^ 5 * M ^ 4) :=
    (monomial_bound_valuation_height_bounds_5 (-8) 0 1 1 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4| ≤ 1 * (H ^ 5 * M ^ 4) :=
    (monomial_bound_valuation_height_bounds_5 (1) 2 0 0 4 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0)
    ((-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2)
  have s2 := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2)
    ((-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3)
  have main_theorem_chain_2_main_implication_chains := abs_add_le
    (1 * a ^ 0 * b ^ 0 * x ^ 4 * z ^ 0 +
      (-2) * a ^ 1 * b ^ 0 * x ^ 2 * z ^ 2 +
      (-8) * a ^ 0 * b ^ 1 * x ^ 1 * z ^ 3)
    (1 * a ^ 2 * b ^ 0 * x ^ 0 * z ^ 4)
  linarith

private theorem cubic_times_z_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤
      12 * (H ^ 5 * M ^ 4) := by
  rw [show 4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3) =
      4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1 +
      4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3 +
      4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4 by ring]
  have h0 : |4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (monomial_bound_valuation_height_bounds_5 (4) 0 0 3 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (monomial_bound_valuation_height_bounds_5 (4) 1 0 1 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4| ≤ 4 * (H ^ 5 * M ^ 4) :=
    (monomial_bound_valuation_height_bounds_5 (4) 0 1 0 4 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1)
    (4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3)
  have s2 := abs_add_le
    (4 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 1 +
      4 * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 3)
    (4 * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 4)
  linarith

private theorem quadratic_z_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |12 * x ^ 2 * z + 16 * a * z ^ 3| ≤
      28 * (H ^ 5 * M ^ 3) := by
  rw [show 12 * x ^ 2 * z + 16 * a * z ^ 3 =
      12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1 +
      16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3 by ring]
  have h0 : |12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (12) 0 0 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3| ≤ 16 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (16) 1 0 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (12 * a ^ 0 * b ^ 0 * x ^ 2 * z ^ 1)
    (16 * a ^ 1 * b ^ 0 * x ^ 0 * z ^ 3)
  linarith

private theorem cubic_form_bound_valuation_height_bounds_5 {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3| ≤
      35 * (H ^ 5 * M ^ 3) := by
  rw [show 3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3 =
      3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0 +
      (-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2 +
      (-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3 by ring]
  have h0 : |3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0| ≤ 3 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (3) 0 0 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |(-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2| ≤ 5 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (-5) 1 0 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3| ≤ 27 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (-27) 0 1 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0)
    ((-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2)
  have s2 := abs_add_le
    (3 * a ^ 0 * b ^ 0 * x ^ 3 * z ^ 0 +
      (-5) * a ^ 1 * b ^ 0 * x ^ 1 * z ^ 2)
    ((-27) * a ^ 0 * b ^ 1 * x ^ 0 * z ^ 3)
  linarith

private theorem discriminant_cubic_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
      4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3| ≤
      336 * (H ^ 5 * M ^ 3) := by
  rw [show 4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
      4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3 =
      16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2 +
      12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3 +
      96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3 by ring]
  have h0 : |16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0| ≤ 16 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (16) 3 0 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0| ≤ 108 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (108) 0 2 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |(-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1| ≤ 4 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (-4) 2 1 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (12) 4 0 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h4 : |88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2| ≤ 88 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (88) 1 2 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h5 : |12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3| ≤ 12 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (12) 3 1 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have reduction_coordinate_height_dichotomy : |96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3| ≤ 96 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (96) 0 3 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0)
    (108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0)
  have s2 := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0)
    ((-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1)
  have main_theorem_chain_2_main_implication_chains := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1)
    (12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2)
  have main_theorem_chain_3_main_implication_chains := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2)
    (88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2)
  have hypotheses_implication_chain := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2)
    (12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3)
  have e6_weight_finset := abs_add_le
    (16 * a ^ 3 * b ^ 0 * x ^ 3 * z ^ 0 +
      108 * a ^ 0 * b ^ 2 * x ^ 3 * z ^ 0 +
      (-4) * a ^ 2 * b ^ 1 * x ^ 2 * z ^ 1 +
      12 * a ^ 4 * b ^ 0 * x ^ 1 * z ^ 2 +
      88 * a ^ 1 * b ^ 2 * x ^ 1 * z ^ 2 +
      12 * a ^ 3 * b ^ 1 * x ^ 0 * z ^ 3)
    (96 * a ^ 0 * b ^ 3 * x ^ 0 * z ^ 3)
  linarith

private theorem higher_cubic_bound {a b x z H M : ℝ} (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
      2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3| ≤
      283 * (H ^ 5 * M ^ 3) := by
  rw [show a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
      2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3 =
      1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2 +
      (-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3 +
      (-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3 by ring]
  have h0 : |1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0| ≤ 1 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (1) 2 1 3 0 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h1 : |5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1| ≤ 5 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (5) 4 0 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h2 : |32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1| ≤ 32 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (32) 1 2 2 1 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h3 : |26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2| ≤ 26 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (26) 3 1 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h4 : |192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2| ≤ 192 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (192) 0 3 1 2 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have h5 : |(-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3| ≤ 3 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (-3) 5 0 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have reduction_coordinate_height_dichotomy : |(-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3| ≤ 24 * (H ^ 5 * M ^ 3) :=
    (monomial_bound_valuation_height_bounds_5 (-24) 2 2 0 3 (by norm_num) hH ha hb hx hz).trans_eq
      (by norm_num)
  have s1 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0)
    (5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1)
  have s2 := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1)
    (32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1)
  have main_theorem_chain_2_main_implication_chains := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1)
    (26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2)
  have main_theorem_chain_3_main_implication_chains := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2)
    (192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2)
  have hypotheses_implication_chain := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2)
    ((-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3)
  have e6_weight_finset := abs_add_le
    (1 * a ^ 2 * b ^ 1 * x ^ 3 * z ^ 0 +
      5 * a ^ 4 * b ^ 0 * x ^ 2 * z ^ 1 +
      32 * a ^ 1 * b ^ 2 * x ^ 2 * z ^ 1 +
      26 * a ^ 3 * b ^ 1 * x ^ 1 * z ^ 2 +
      192 * a ^ 0 * b ^ 3 * x ^ 1 * z ^ 2 +
      (-3) * a ^ 5 * b ^ 0 * x ^ 0 * z ^ 3)
    ((-24) * a ^ 2 * b ^ 2 * x ^ 0 * z ^ 3)
  linarith

private theorem max_bound_from_form_values {a b x z H M N : ℝ} (hd : 1 ≤ |4 * a ^ 3 + 27 * b ^ 2|)
    (hH : 1 ≤ H) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ M) (hz : |z| ≤ M) (hM : 0 < M) (hmax : M ≤ max |x| |z|)
    (hU : |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤ N)
    (hV : |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤ N) :
    M ^ 4 ≤ 619 * (H ^ 5 * N) := by
  have hN : 0 ≤ N := (abs_nonneg _).trans hU
  have h0 : 0 ≤ H ^ 5 * M ^ 3 :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hH) 5) (pow_pos hM 3).le
  have key : ∀ w f g : ℝ, |f| ≤ 619 * (H ^ 5 * M ^ 3) → |g| ≤ 619 * (H ^ 5 * M ^ 3) →
      (4 * (4 * a ^ 3 + 27 * b ^ 2) * w ^ 7 =
        f * (x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4) +
          g * (4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3))) →
      4 * |w| ^ 7 ≤ 1238 * (H ^ 5 * M ^ 3) * N := by
    intro w f g hf hg hw
    have h1 : 4 * |w| ^ 7 ≤ |4 * (4 * a ^ 3 + 27 * b ^ 2) * w ^ 7| := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := pow_nonneg (abs_nonneg w) 7
      nlinarith
    rw [hw] at h1
    have h2 := abs_add_le (f * (x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4))
      (g * (4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)))
    rw [abs_mul, abs_mul] at h2
    have h3 : |f| * |x ^ 4 - 2 * a * x ^ 2 * z ^ 2 - 8 * b * x * z ^ 3 + a ^ 2 * z ^ 4| ≤
        619 * (H ^ 5 * M ^ 3) * N :=
      mul_le_mul hf hU (abs_nonneg _) (by positivity)
    have h4 : |g| * |4 * z * (x ^ 3 + a * x * z ^ 2 + b * z ^ 3)| ≤ 619 * (H ^ 5 * M ^ 3) * N :=
      mul_le_mul hg hV (abs_nonneg _) (by positivity)
    linarith
  have exp_bound_mem := key z (12 * x ^ 2 * z + 16 * a * z ^ 3)
    (-(3 * x ^ 3 - 5 * a * x * z ^ 2 - 27 * b * z ^ 3))
    ((quadratic_z_bound hH ha hb hx hz).trans (by linarith))
    ((abs_neg _).trans_le ((cubic_form_bound_valuation_height_bounds_5 hH ha hb hx hz).trans (by linarith)))
    (by ring)
  have key_lemma_result := key x
    (4 * (4 * a ^ 3 + 27 * b ^ 2) * x ^ 3 - 4 * a ^ 2 * b * x ^ 2 * z +
        4 * a * (3 * a ^ 3 + 22 * b ^ 2) * x * z ^ 2 + 12 * b * (a ^ 3 + 8 * b ^ 2) * z ^ 3)
    (a ^ 2 * b * x ^ 3 + a * (5 * a ^ 3 + 32 * b ^ 2) * x ^ 2 * z +
        2 * b * (13 * a ^ 3 + 96 * b ^ 2) * x * z ^ 2 - 3 * a ^ 2 * (a ^ 3 + 8 * b ^ 2) * z ^ 3)
    ((discriminant_cubic_bound hH ha hb hx hz).trans (by linarith))
    ((higher_cubic_bound hH ha hb hx hz).trans (by linarith))
    (by ring)
  have poly_bound : M ^ 7 ≤ |x| ^ 7 + |z| ^ 7 := by
    rcases le_total |x| |z| with h | h
    · rw [max_eq_right h] at hmax
      have := pow_le_pow_left₀ hM.le hmax 7
      have := pow_nonneg (abs_nonneg x) 7
      linarith
    · rw [max_eq_left h] at hmax
      have := pow_le_pow_left₀ hM.le hmax 7
      have := pow_nonneg (abs_nonneg z) 7
      linarith
  have h7 : M ^ 3 * (4 * M ^ 4) ≤ M ^ 3 * (2476 * (H ^ 5 * N)) := by
    have : 4 * M ^ 7 ≤ 2476 * (H ^ 5 * M ^ 3) * N := by linarith
    calc M ^ 3 * (4 * M ^ 4) = 4 * M ^ 7 := by ring
      _ ≤ 2476 * (H ^ 5 * M ^ 3) * N := this
      _ = M ^ 3 * (2476 * (H ^ 5 * N)) := by ring
  have := le_of_mul_le_mul_left h7 (pow_pos hM 3)
  linarith

private theorem quartic_form_expansion (A B : ℤ) (v : Fin 2 → ℝ) :
    duplication_map A B v 0 = v 0 ^ 4 - 2 * (A : ℝ) * v 0 ^ 2 * v 1 ^ 2 - 8 * (B : ℝ) * v 0 * v 1 ^ 3 +
      (A : ℝ) ^ 2 * v 1 ^ 4 := rfl

private theorem binary_quartic_form_coeff_one (A B : ℤ) (v : Fin 2 → ℝ) :
    duplication_map A B v 1 = 4 * v 1 * (v 0 ^ 3 + (A : ℝ) * v 0 * v 1 ^ 2 + (B : ℝ) * v 1 ^ 3) := rfl

private theorem binary_quartic_form_norm_bound {A B : ℤ} {H : ℝ} (hH : 1 ≤ H) (ha : |(A : ℝ)| ≤ H)
    (hb : |(B : ℝ)| ≤ H) (v : Fin 2 → ℝ) : ‖duplication_map A B v‖ ≤ 12 * (H ^ 5 * ‖v‖ ^ 4) := by
  have hx : |v 0| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 0)
  have hz : |v 1| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 1)
  have h0 : 0 ≤ H := zero_le_one.trans hH
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [Real.norm_eq_abs, quartic_form_expansion]
    exact quartic_form_bound hH ha hb hx hz
  · rw [Real.norm_eq_abs, binary_quartic_form_coeff_one]
    exact cubic_times_z_bound hH ha hb hx hz

private theorem quartic_form_lower_bound {A B : ℤ} {H : ℝ} (hD : elliptic_curve_discriminant A B ≠ 0) (hH : 1 ≤ H)
    (ha : |(A : ℝ)| ≤ H) (hb : |(B : ℝ)| ≤ H) {v : Fin 2 → ℝ} (boolean_component_weight : v ≠ 0) :
    ‖v‖ ^ 4 ≤ 619 * (H ^ 5 * ‖duplication_map A B v‖) := by
  have hx : |v 0| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 0)
  have hz : |v 1| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v 1)
  have hmax : ‖v‖ ≤ max |v 0| |v 1| :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.forall_fin_two.2
      ⟨by rw [Real.norm_eq_abs]; exact le_max_left _ _,
        by rw [Real.norm_eq_abs]; exact le_max_right _ _⟩)
  have hd : 1 ≤ |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| := by
    have h1 : (1 : ℤ) ≤ |elliptic_curve_discriminant A B| := Int.one_le_abs hD
    have h2 : ((elliptic_curve_discriminant A B : ℤ) : ℝ) = 4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
      push_cast [elliptic_curve_discriminant]
      ring
    rw [← h2]
    exact_mod_cast h1
  have hU : |v 0 ^ 4 - 2 * (A : ℝ) * v 0 ^ 2 * v 1 ^ 2 - 8 * (B : ℝ) * v 0 * v 1 ^ 3 +
      (A : ℝ) ^ 2 * v 1 ^ 4| ≤ ‖duplication_map A B v‖ := by
    rw [← quartic_form_expansion]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ 0)
  have hV : |4 * v 1 * (v 0 ^ 3 + (A : ℝ) * v 0 * v 1 ^ 2 + (B : ℝ) * v 1 ^ 3)| ≤
      ‖duplication_map A B v‖ := by
    rw [← binary_quartic_form_coeff_one]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ 1)
  exact max_bound_from_form_values hd hH ha hb hx hz (norm_pos_iff.2 boolean_component_weight) hmax hU hV

theorem log_norm_quartic_bound_at_fifteen : log_norm_bound_at_specific_C := by
  unfold log_norm_bound_at_specific_C log_norm_quartic_bound
  intro A B hD v boolean_component_weight
  rw [show ((base_exponent_fifteen : ℕ) : ℝ) = 15 by norm_num [base_exponent_fifteen]]
  have hM : 0 < ‖v‖ := norm_pos_iff.2 boolean_component_weight
  have h_le_sup_left : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h
      exact le_self_pow₀ h1 (by norm_num)
  have h_sup_le_sup : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rcases eq_or_ne B 0 with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [← sq_abs]
      exact le_self_pow₀ h1 (by norm_num)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = max (max (|(A : ℝ)| ^ 3) ((B : ℝ) ^ 2)) 2 := ⟨_, rfl⟩
  have hS : log_height_bound_valuation_height_bounds_5_3 A B = Real.log E := by rw [hE]; rfl
  have implies_euclidean_plane : 2 ≤ E := hE ▸ le_max_right _ _
  have h_e_eq_zero : 0 < E := by linarith
  obtain ⟨H, h_diff_on_ball_4⟩ : ∃ H : ℝ, H = max (max |(A : ℝ)| |(B : ℝ)|) 1 := ⟨_, rfl⟩
  have hH : 1 ≤ H := h_diff_on_ball_4 ▸ le_max_right _ _
  have ha : |(A : ℝ)| ≤ H := h_diff_on_ball_4 ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hb : |(B : ℝ)| ≤ H := h_diff_on_ball_4 ▸ (le_max_right _ _).trans (le_max_left _ _)
  have h_ring_hypothesis : H ≤ E := by
    rw [h_diff_on_ball_4, hE]
    exact max_le (max_le (h_le_sup_left.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (h_sup_le_sup.trans ((le_max_right _ _).trans (le_max_left _ _)))) (by norm_num)
  have h_height_lower_bound : H ^ 5 ≤ E ^ 5 := pow_le_pow_left₀ (by linarith) h_ring_hypothesis 5
  have h_nonneg_1024_a : (1024 : ℝ) ≤ E ^ 10 :=
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ E ^ 10 := pow_le_pow_left₀ (by norm_num) implies_euclidean_plane 10
  have bound_monotone_exponent := binary_quartic_form_norm_bound hH ha hb v
  have ideal_restriction_norm_bound := quartic_form_lower_bound hD hH ha hb boolean_component_weight
  have valuation_bound_submodule_2 : 0 ≤ ‖duplication_map A B v‖ := norm_nonneg _
  have h_matroid_closure_2 : 0 < ‖v‖ ^ 4 := pow_pos hM 4
  have valuation_integrality_spectral_2 : 0 < E ^ 5 := pow_pos h_e_eq_zero 5
  have h_pow_split_2 : E ^ 15 = E ^ 10 * E ^ 5 := by ring
  have h_upper_bound_10 : ‖duplication_map A B v‖ ≤ E ^ 15 * ‖v‖ ^ 4 := by
    have : 12 * (H ^ 5 * ‖v‖ ^ 4) ≤ E ^ 10 * (E ^ 5 * ‖v‖ ^ 4) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h_height_lower_bound h_matroid_closure_2.le) (by positivity)
        (by linarith)
    rw [h_pow_split_2, mul_assoc]
    linarith
  have low_bound_apply : ‖v‖ ^ 4 ≤ E ^ 15 * ‖duplication_map A B v‖ := by
    have : 619 * (H ^ 5 * ‖duplication_map A B v‖) ≤ E ^ 10 * (E ^ 5 * ‖duplication_map A B v‖) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h_height_lower_bound valuation_bound_submodule_2) (by positivity)
        (by linarith)
    rw [h_pow_split_2, mul_assoc]
    linarith
  have h_pos_n : 0 < ‖duplication_map A B v‖ :=
    pos_of_mul_pos_right (h_matroid_closure_2.trans_le low_bound_apply) (pow_pos h_e_eq_zero 15).le
  have l1 := Real.log_le_log h_pos_n h_upper_bound_10
  have q_times_H1_times_exp_le_H1_pi := Real.log_le_log h_matroid_closure_2 low_bound_apply
  rw [Real.log_mul (pow_pos h_e_eq_zero 15).ne' h_matroid_closure_2.ne', Real.log_pow, Real.log_pow] at l1
  rw [Real.log_mul (pow_pos h_e_eq_zero 15).ne' h_pos_n.ne', Real.log_pow, Real.log_pow] at q_times_H1_times_exp_le_H1_pi
  push_cast at l1 q_times_H1_times_exp_le_H1_pi
  rw [hS, abs_le]
  constructor <;> linarith

end valuation_height_bounds_4
