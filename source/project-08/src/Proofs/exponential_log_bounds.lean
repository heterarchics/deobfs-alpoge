module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace valuation_height_bounds_4

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace theta_energy_estimates

namespace exponential_log_bounds_2

variable {p : ℕ} [Fact p.Prime]


private def two_pow (m : ℕ) : ℕ := 2 ^ m

private theorem two_pow_monotone_exponential_log_bounds {k m : ℕ} (h : k ≤ m) : (2 : ℕ) ^ k ≤ two_pow m :=
  Nat.pow_le_pow_right (by norm_num) h

omit [Fact p.Prime] in
theorem log_p_lower_bound_weaker (hp : security_parameter_bound ≤ p) : (10 : ℝ) ^ 11 ≤ Real.log p := by
  have h : (2 : ℕ) ^ (2 ^ 40) ≤ two_pow (2 ^ 160) := two_pow_monotone_exponential_log_bounds (by norm_num)
  have h' : (((2 : ℕ) ^ (2 ^ 40) : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr (h.trans hp)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h'
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  have h2 := Real.log_two_gt_d9
  push_cast at hl
  clear h h' hp
  norm_num at hl ⊢
  linarith

omit [Fact p.Prime] in
theorem p_lower_bound_10k (hp : security_parameter_bound ≤ p) : 10 ^ 4 ≤ p := by
  have h : (2 : ℕ) ^ 14 ≤ two_pow (2 ^ 160) := two_pow_monotone_exponential_log_bounds (by norm_num)
  have h' : (2 : ℕ) ^ 14 ≤ p := h.trans hp
  calc 10 ^ 4 ≤ (2 : ℕ) ^ 14 := by norm_num
    _ ≤ p := h'

omit [Fact p.Prime] in
private theorem p_exp_log_and_log_bound (hp : security_parameter_bound ≤ p) :
    (p : ℝ) = Real.exp (Real.log p) ∧ (10 : ℝ) ^ 11 ≤ Real.log p := by
  refine ⟨(Real.exp_log ?_).symm, log_p_lower_bound_weaker hp⟩
  have := p_lower_bound_10k hp
  positivity

private theorem x_sq_div_two_le_exp_x {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have := Real.pow_div_factorial_le_exp x hx 2
  norm_num [Nat.factorial] at this
  linarith

omit [Fact p.Prime] in
private theorem log_p_lower_bounds_and_powers (hp : security_parameter_bound ≤ p) :
    (10 : ℝ) ^ 11 ≤ Real.log p ∧ (10 : ℝ) ^ 11 ≤ p ∧ 200 * Real.log p ≤ p ∧
      Real.exp (5 * Real.log p) = (p : ℝ) ^ 5 ∧ Real.exp (6 * Real.log p) = (p : ℝ) ^ 6 := by
  obtain ⟨hpe, hL⟩ := p_exp_log_and_log_bound hp
  clear hp
  have hsq := x_sq_div_two_le_exp_x (le_trans (by norm_num) hL : (0 : ℝ) ≤ Real.log p)
  rw [← hpe] at hsq
  have h1 := Real.add_one_le_exp (Real.log p)
  rw [← hpe] at h1
  refine ⟨hL, by linarith, by nlinarith, ?_, ?_⟩
  · rw [show 5 * Real.log p = Real.log p + Real.log p + Real.log p + Real.log p + Real.log p by ring]
    simp only [Real.exp_add]
    rw [← hpe]
    ring
  · rw [show 6 * Real.log p = Real.log p + Real.log p + Real.log p + Real.log p + Real.log p + Real.log p by ring]
    simp only [Real.exp_add]
    rw [← hpe]
    ring

omit [Fact p.Prime] in
theorem exponential_ratio_bound (hp : security_parameter_bound ≤ p) {y : ℝ} (hy : 1 ≤ y) :
    48 ^ 3 * (Real.exp (-(π * y * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * y / p)) / 4))
      ≤ 1 / 10 := by
  obtain ⟨hL, hP, hPL, h5, -⟩ := log_p_lower_bounds_and_powers hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  have hP0 : 0 < P := by linarith
  have hpi := Real.pi_gt_three
  have hc : P / 100 ≤ P / 96 - 200 / P := by
    have : 200 / P ≤ P / 2400 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      nlinarith
    linarith
  have v_le_bound_expr : -(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P) = -(π * y * (P / 96 - 200 / P)) := by
    field_simp
    ring
  have exp_nilpotent_intertiner : -(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P) ≤ -(5 * L) := by
    rw [v_le_bound_expr, neg_le_neg_iff]
    have h0 : 0 ≤ P / 100 := by positivity
    have : 3 * 1 * (P / 100) ≤ π * y * (P / 96 - 200 / P) := by
      exact mul_le_mul (by nlinarith) hc h0 (by positivity)
    linarith
  have hrw : Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P))) * (40 * P) ^ 2 / (Real.exp (-(200 * π * y / P)) / 4) =
      6400 * P ^ 2 * Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P)) := by
    rw [Real.exp_sub]
    field_simp
    ring
  rw [hrw]
  have hE : Real.exp (-(π * y * (P ^ 2 / 2) / (48 * P)) - -(200 * π * y / P)) ≤ 1 / P ^ 5 := by
    calc _ ≤ Real.exp (-(5 * L)) := Real.exp_le_exp.mpr exp_nilpotent_intertiner
      _ = 1 / P ^ 5 := by rw [Real.exp_neg, h5, one_div]
  have h_theta : (10 : ℝ) ^ 33 ≤ P ^ 3 := by
    calc (10 : ℝ) ^ 33 = ((10 : ℝ) ^ 11) ^ 3 := by norm_num
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP 3
  calc 48 ^ 3 * (6400 * P ^ 2 * Real.exp _) ≤ 48 ^ 3 * (6400 * P ^ 2 * (1 / P ^ 5)) := by gcongr
    _ = 48 ^ 3 * 6400 / P ^ 3 := by field_simp
    _ ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

omit [Fact p.Prime] in
theorem scaled_exponential_ratio_bound (hp : security_parameter_bound ≤ p) {y : ℝ} (hy : Real.log p ^ 20 ≤ y) :
    4 * p * (48 ^ 3 * (Real.exp (-(π * y * p / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * y / p)) / 4)))
      ≤ 1 / 10 := by
  obtain ⟨hL, hP, hPL, -, reduction_coordinate_height_dichotomy⟩ := log_p_lower_bounds_and_powers hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  have hP0 : 0 < P := by linarith
  have hpi := Real.pi_gt_three
  have complexification_tensor_lift : 1 ≤ L := le_trans (by norm_num) hL
  have h_le_pow : L ≤ L ^ 19 := le_self_pow₀ complexification_tensor_lift (by norm_num)
  have h_pow_le_10 : L * L ≤ L ^ 20 := by
    calc L * L ≤ L * L ^ 19 := mul_le_mul_of_nonneg_left h_le_pow (by linarith)
      _ = L ^ 20 := by ring
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have hc : 1 / 96 ≤ 1 / 48 - 200 / P := by
    have : 200 / P ≤ 1 / 96 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      nlinarith
    linarith
  have v_le_bound_expr : -(π * y * P / (48 * P)) - -(200 * π * y / P) = -(π * y * (1 / 48 - 200 / P)) := by
    field_simp
    ring
  have exp_nilpotent_intertiner : -(π * y * P / (48 * P)) - -(200 * π * y / P) ≤ -(6 * L) := by
    rw [v_le_bound_expr, neg_le_neg_iff]
    have : 3 * y * (1 / 96) ≤ π * y * (1 / 48 - 200 / P) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpi.le hy0) hc (by norm_num) (by positivity)
    nlinarith
  have hrw : Real.exp (-(π * y * P / (48 * P))) * (40 * P) ^ 2 / (Real.exp (-(200 * π * y / P)) / 4) =
      6400 * P ^ 2 * Real.exp (-(π * y * P / (48 * P)) - -(200 * π * y / P)) := by
    rw [Real.exp_sub]
    field_simp
    ring
  rw [hrw]
  have hE : Real.exp (-(π * y * P / (48 * P)) - -(200 * π * y / P)) ≤ 1 / P ^ 6 := by
    calc _ ≤ Real.exp (-(6 * L)) := Real.exp_le_exp.mpr exp_nilpotent_intertiner
      _ = 1 / P ^ 6 := by rw [Real.exp_neg, reduction_coordinate_height_dichotomy, one_div]
  have h_theta : (10 : ℝ) ^ 33 ≤ P ^ 3 := by
    calc (10 : ℝ) ^ 33 = ((10 : ℝ) ^ 11) ^ 3 := by norm_num
      _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP 3
  calc 4 * P * (48 ^ 3 * (6400 * P ^ 2 * Real.exp _)) ≤ 4 * P * (48 ^ 3 * (6400 * P ^ 2 * (1 / P ^ 6))) := by
        gcongr
    _ = 4 * 48 ^ 3 * 6400 / P ^ 3 := by field_simp
    _ ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

omit [Fact p.Prime] in
private theorem exp_log_p_over_20_identities (hp : security_parameter_bound ≤ p) :
    Real.exp (Real.log p / 20) ^ 20 = p ∧ Real.exp (Real.log p / 20) ^ 10 = √p ∧
      (10 : ℝ) ^ 9 ≤ Real.exp (Real.log p / 20) := by
  obtain ⟨hpe, hL⟩ := p_exp_log_and_log_bound hp
  clear hp
  have h_pow_le_pow_7 : Real.exp (Real.log p / 20) ^ 20 = p := by
    rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * (Real.log p / 20) = Real.log p by push_cast; ring]
    exact hpe.symm
  refine ⟨h_pow_le_pow_7, ?_, ?_⟩
  · rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (Real.log p / 20) = Real.log p / 2 by push_cast; ring,
      Real.exp_half, ← hpe]
  · have := Real.add_one_le_exp (Real.log p / 20)
    linarith

omit [Fact p.Prime] in
theorem sqrt_ratio_expression_bound (hp : security_parameter_bound ≤ p) {y : ℝ} (hy : (p : ℝ) ^ (9 / 10 : ℝ) < y) :
    48 ^ 3 * (4 * p * (48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))) * √(48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))
      ≤ 1 / 10 := by
  obtain ⟨hpe, hL⟩ := p_exp_log_and_log_bound hp
  obtain ⟨pm_nonzero, q_bracket_ne_zero, hq⟩ := exp_log_p_over_20_identities hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  set q := Real.exp (L / 20)
  have zero_character_bounded_denominator : 0 < q := Real.exp_pos _
  have hP0 : 0 < P := by rw [hpe]; exact Real.exp_pos _
  have h_sub_ne_zero : P ^ (9 / 10 : ℝ) = q ^ 18 := by
    rw [Real.rpow_def_of_pos hP0, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h_sub_ne_zero] at hy
  have hy0 : 0 < y := lt_trans (by positivity) hy
  set r := √(P / y)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r < q := by
    rw [Real.sqrt_lt' zero_character_bounded_denominator, div_lt_iff₀ hy0, ← pm_nonzero]
    have : q ^ 2 * q ^ 18 < q ^ 2 * y := mul_lt_mul_of_pos_left hy (by positivity)
    calc q ^ 20 = q ^ 2 * q ^ 18 := by ring
      _ < _ := this
  have hsq : √(48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P)) = 4800 * (1 + r) / q ^ 10 := by
    rw [show 48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P) = (4800 * (1 + r) / q ^ 10) ^ 2 by
      rw [← pm_nonzero]
      field_simp
      ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have integral_valued_implies_bounded_denominator : 1 ≤ q := le_trans (by norm_num) hq
  have h1r : 1 + r ≤ 2 * q := by linarith
  calc 48 ^ 3 * (4 * P * (48 ^ 2 * (10 ^ 4 * (1 + r) ^ 2 / P))) * (4800 * (1 + r) / q ^ 10)
        = 48 ^ 5 * 4 * 10 ^ 4 * 4800 * (1 + r) ^ 3 / q ^ 10 := by
          field_simp
    _ ≤ 48 ^ 5 * 4 * 10 ^ 4 * 4800 * (2 * q) ^ 3 / q ^ 10 := by gcongr
    _ = 48 ^ 5 * 4 * 10 ^ 4 * 4800 * 8 / q ^ 7 := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          ring
    _ ≤ 1 / 10 := by
      have : ((10 : ℝ) ^ 9) ^ 7 ≤ q ^ 7 := pow_le_pow_left₀ (by norm_num) hq 7
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

private theorem one_plus_r_squared_le_four_r_squared {r : ℝ} (h : 1 ≤ r) : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith

private theorem sqrt_expression_upper_bound_exponential_log_bounds {P y L : ℝ} (hP0 : 0 < P) (hy0 : 0 < y) (complexification_tensor_lift : 1 ≤ L) (hy : L ^ 20 ≤ y)
    (hr1 : 1 ≤ √(P / y)) : √(48 ^ 2 * (10 ^ 4 * (1 + √(P / y)) ^ 2 / P)) ≤ 9600 / L ^ 10 := by
  have l_pos : 0 < L := by linarith
  rw [show 9600 / L ^ 10 = √((9600 / L ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have h1 : (1 + √(P / y)) ^ 2 ≤ 4 * (P / y) := by
    rw [← Real.sq_sqrt (div_nonneg hP0.le hy0.le), Real.sqrt_sq (Real.sqrt_nonneg _)]
    exact one_plus_r_squared_le_four_r_squared hr1
  have h2 : 1 / y ≤ 1 / L ^ 20 := one_div_le_one_div_of_le (by positivity) hy
  calc 48 ^ 2 * (10 ^ 4 * (1 + √(P / y)) ^ 2 / P) ≤ 48 ^ 2 * (10 ^ 4 * (4 * (P / y)) / P) := by gcongr
    _ = 9600 ^ 2 * (1 / y) := by field_simp; ring
    _ ≤ 9600 ^ 2 * (1 / L ^ 20) := by gcongr
    _ = (9600 / L ^ 10) ^ 2 := by field_simp

private theorem rational_expression_bound_by_L_power {P A B L : ℝ} (hP1 : 1 ≤ P) (complexification_tensor_lift : 1 ≤ L) (h_poly_coeff_nonneg : 0 ≤ A) (hB0 : 0 ≤ B)
    (hAB : A * B ≤ 100 * L ^ 2 * P) (h_log_nonneg_9 : 0 ≤ Real.log A) (nonvanishing_log_representation : Real.log A ≤ 3 / 2 * L - 1) :
    (4 * P * (2 * P ^ 2 / P ^ 9) + (4 * P + 4 * (10 ^ 5 * (1 + A * B / P) * (A * B) * (1 + Real.log A) ^ 2))) / P
      ≤ 17 * 10 ^ 9 * L ^ 6 := by
  have hP0 : 0 < P := by linarith
  have e1 : (4 * P * (2 * P ^ 2 / P ^ 9) + (4 * P + 4 * (10 ^ 5 * (1 + A * B / P) * (A * B) * (1 + Real.log A) ^ 2))) / P
      = 8 / P ^ 7 + 4 + 4 * 10 ^ 5 * (1 + A * B / P) * (A * B / P) * (1 + Real.log A) ^ 2 := by
    field_simp
    ring
  rw [e1]
  have f1 : 8 / P ^ 7 ≤ 8 := div_le_self (by norm_num) (one_le_pow₀ hP1)
  have f2 : A * B / P ≤ 100 * L ^ 2 := by rw [div_le_iff₀ hP0]; linarith
  have parametric_hypotheses_imply_cardinality_bound : (1 + Real.log A) ^ 2 ≤ 4 * L ^ 2 := by
    have g1 : 0 ≤ 1 + Real.log A := by linarith
    have g2 : 1 + Real.log A ≤ 2 * L := by linarith
    calc (1 + Real.log A) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ g1 g2 2
      _ = 4 * L ^ 2 := by ring
  have pair_four_eq_and : 0 ≤ A * B / P := by positivity
  have G_property_7 : 1 ≤ L ^ 2 := one_le_pow₀ complexification_tensor_lift
  have pair_five_eq_ex : 1 + A * B / P ≤ 101 * L ^ 2 := by linarith
  have G_property_6 : 1 ≤ L ^ 6 := one_le_pow₀ complexification_tensor_lift
  have g_satisfies_property_8 : (4 : ℝ) * 10 ^ 5 * (101 * L ^ 2) * (100 * L ^ 2) * (4 * L ^ 2) = 16160000000 * L ^ 6 := by ring
  calc 8 / P ^ 7 + 4 + 4 * 10 ^ 5 * (1 + A * B / P) * (A * B / P) * (1 + Real.log A) ^ 2
      ≤ 8 + 4 + 4 * 10 ^ 5 * (101 * L ^ 2) * (100 * L ^ 2) * (4 * L ^ 2) := by gcongr
    _ ≤ 17 * 10 ^ 9 * L ^ 6 := by rw [g_satisfies_property_8]; linarith

private theorem product_bound_one_tenth {T S L : ℝ} (hL : (10 : ℝ) ^ 11 ≤ L) (hT : T ≤ 17 * 10 ^ 9 * L ^ 6)
    (hS0 : 0 ≤ S) (hS : S ≤ 9600 / L ^ 10) : 48 ^ 3 * (48 ^ 2 * T * S) ≤ 1 / 10 := by
  have l_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have analytic_coord_subalg : ((10 : ℝ) ^ 11) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
  calc 48 ^ 3 * (48 ^ 2 * T * S) ≤ 48 ^ 3 * (48 ^ 2 * (17 * 10 ^ 9 * L ^ 6) * (9600 / L ^ 10)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) hS hS0 (by positivity)
    _ = 48 ^ 5 * 17 * 10 ^ 9 * 9600 / L ^ 4 := by field_simp
    _ ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        norm_num at analytic_coord_subalg ⊢
        linarith

omit [Fact p.Prime] in
theorem floor_product_main_bound (hp : security_parameter_bound ≤ p) {y : ℝ} (hy : Real.log p ^ 20 ≤ y) (hy' : y ≤ (p : ℝ) ^ (9 / 10 : ℝ)) :
    1 ≤ ⌊Real.log p * √(p / y)⌋₊ ∧ ⌊Real.log p * √(p / y)⌋₊ ≤ ⌊100 * Real.log p * √(p * y)⌋₊ ∧
      4 * ⌊100 * Real.log p * √(p * y)⌋₊ < p ∧ 48 * ⌊Real.log p * √(p / y)⌋₊ < p ∧
      48 ^ 3 * (48 ^ 2 * ((4 * p * (2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9) + (4 * p + 4 * (10 ^ 5 *
        (1 + ⌊Real.log p * √(p / y)⌋₊ * ⌊100 * Real.log p * √(p * y)⌋₊ / p) *
        (⌊Real.log p * √(p / y)⌋₊ * ⌊100 * Real.log p * √(p * y)⌋₊) * (1 + Real.log ⌊Real.log p * √(p / y)⌋₊) ^ 2))) / p) *
        √(48 ^ 2 * (10 ^ 4 * (1 + √(p / y)) ^ 2 / p))) ≤ 1 / 10 := by
  obtain ⟨hpe, hL⟩ := p_exp_log_and_log_bound hp
  obtain ⟨pm_nonzero, q_bracket_ne_zero, hq⟩ := exp_log_p_over_20_identities hp
  clear hp
  set L := Real.log p
  set P : ℝ := (p : ℝ)
  set q := Real.exp (L / 20)
  have zero_character_bounded_denominator : 0 < q := Real.exp_pos _
  have hP0 : 0 < P := by rw [hpe]; exact Real.exp_pos _
  have complexification_tensor_lift : 1 ≤ L := le_trans (by norm_num) hL
  have h_sub_ne_zero : P ^ (9 / 10 : ℝ) = q ^ 18 := by
    rw [Real.rpow_def_of_pos hP0, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h_sub_ne_zero] at hy'
  have h_l_exists : L ^ 2 / 800 ≤ q := by
    have := x_sq_div_two_le_exp_x (by linarith : (0 : ℝ) ≤ L / 20)
    linarith [show (L / 20) ^ 2 / 2 = L ^ 2 / 800 by ring]
  have integral_valued_implies_bounded_denominator : 1 ≤ q := le_trans (by norm_num) hq
  have h_ql : 400 * L < q := by nlinarith
  have hy1 : 1 ≤ y := le_trans (one_le_pow₀ complexification_tensor_lift) hy
  have hy0 : 0 < y := by linarith
  have h_deriv_approx : P / y ≤ P := div_le_self hP0.le hy1
  have hr1 : 1 ≤ √(P / y) := by
    rw [Real.one_le_sqrt, le_div_iff₀ hy0, one_mul, ← pm_nonzero]
    calc y ≤ q ^ 18 := hy'
      _ ≤ q ^ 20 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  have h_aeval_in_p : √(P / y) ≤ q ^ 10 := by rw [q_bracket_ne_zero]; exact Real.sqrt_le_sqrt h_deriv_approx
  have hbq : √(P * y) ≤ q ^ 19 := by
    rw [show q ^ 19 = √((q ^ 19) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [← pm_nonzero]
    calc q ^ 20 * y ≤ q ^ 20 * q ^ 18 := mul_le_mul_of_nonneg_left hy' (by positivity)
      _ = (q ^ 19) ^ 2 := by ring
  have h_r_le_r_prime : √(P / y) * √(P * y) = P := by
    rw [← Real.sqrt_mul (div_nonneg hP0.le hy0.le), show P / y * (P * y) = P ^ 2 by field_simp]
    exact Real.sqrt_sq hP0.le
  set a := L * √(P / y) with ha
  set b := 100 * L * √(P * y) with hb
  have imaginary_part_inequality : 1 ≤ a := by nlinarith
  have hab : a ≤ b := by
    have : √(P / y) ≤ √(P * y) := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have corollary_Q : 0 ≤ b := by positivity
  have hAa : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith)
  have h_extra_bound_3 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le corollary_Q
  have hA1 : 1 ≤ ⌊a⌋₊ := (Nat.one_le_floor_iff a).mpr imaginary_part_inequality
  have lift_seq_eq_upper : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast hA1
  refine ⟨hA1, Nat.floor_le_floor hab, ?_, ?_, ?_⟩
  · have : (4 * ⌊b⌋₊ : ℝ) < P := by
      rw [← pm_nonzero]
      calc (4 * ⌊b⌋₊ : ℝ) ≤ 4 * b := by linarith
        _ ≤ 4 * (100 * L * q ^ 19) := by rw [hb]; gcongr
        _ < q * q ^ 19 := by nlinarith [pow_pos zero_character_bounded_denominator 19]
        _ = q ^ 20 := by ring
    exact (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact this)
  · have : (48 * ⌊a⌋₊ : ℝ) < P := by
      rw [← pm_nonzero]
      have q_le_q_pow_ten : q ≤ q ^ 10 := le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)
      calc (48 * ⌊a⌋₊ : ℝ) ≤ 48 * a := by linarith
        _ ≤ 48 * (L * q ^ 10) := by rw [ha]; gcongr
        _ < q ^ 10 * q ^ 10 := by nlinarith [pow_pos zero_character_bounded_denominator 10]
        _ = q ^ 20 := by ring
    exact (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact this)
  · set A : ℝ := (⌊a⌋₊ : ℝ)
    set B : ℝ := (⌊b⌋₊ : ℝ)
    have hAB : A * B ≤ 100 * L ^ 2 * P := by
      calc A * B ≤ a * b := mul_le_mul hAa h_extra_bound_3 (by positivity) (by linarith)
        _ = 100 * L ^ 2 * (√(P / y) * √(P * y)) := by rw [ha, hb]; ring
        _ = 100 * L ^ 2 * P := by rw [h_r_le_r_prime]
    have height_log_bound : 0 ≤ Real.log A := Real.log_nonneg lift_seq_eq_upper
    have det_ratio_in_z : Real.log A ≤ 3 / 2 * L - 1 := by
      have h1 : Real.log A ≤ Real.log (L * q ^ 10) :=
        Real.log_le_log (by linarith) (hAa.trans (by rw [ha]; gcongr))
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h1
      have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L)
      push_cast at h1
      linarith
    have hP1 : 1 ≤ P := by rw [← pm_nonzero]; exact one_le_pow₀ integral_valued_implies_bounded_denominator
    exact product_bound_one_tenth hL
      (rational_expression_bound_by_L_power hP1 complexification_tensor_lift (by positivity) (by positivity) hAB height_log_bound det_ratio_in_z)
      (Real.sqrt_nonneg _) (sqrt_expression_upper_bound_exponential_log_bounds hP0 hy0 complexification_tensor_lift hy hr1)


end exponential_log_bounds_2

end theta_energy_estimates

end valuation_height_bounds_4
