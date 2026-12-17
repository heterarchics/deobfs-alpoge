module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Proofs.log_power_asymptotics

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open Real Filter

noncomputable def truncated_scale (h₀ x : ℝ) : ℝ := Real.log x / ⌈x ^ h₀ * Real.log x⌉₊

theorem log_over_ceil_pow_log_asymptotic_bounds {h₀ b : ℝ} (hh₀ : 0 < h₀) (hb : 0 < b) : ∀ᶠ x : ℝ in atTop,
    1 < x ∧ x ^ (-(h₀ + 1)) ≤ truncated_scale h₀ x ∧ truncated_scale h₀ x ≤ x ^ (-h₀) ∧ truncated_scale h₀ x ≤ b ∧
      1 ≤ ⌈x ^ h₀ * Real.log x⌉₊ ∧ (⌈x ^ h₀ * Real.log x⌉₊ : ℝ) ≤ x ^ (h₀ + 1) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    polylog_le_power_eventually 2 h₀ (h₀ + 1) 1 (by linarith),
    (tendsto_rpow_neg_atTop hh₀).eventually (gt_mem_nhds hb)] with x h1 hL h2 hb'
  have hx0 : 0 < x := by linarith
  have hxh : 1 ≤ x ^ h₀ := Real.one_le_rpow h1.le hh₀.le
  rw [pow_one] at h2
  have reduce_polynomial_identity_to_S : truncated_scale h₀ x = Real.log x / ⌈x ^ h₀ * Real.log x⌉₊ := rfl
  set L := Real.log x with hessian_def
  set P := x ^ h₀ * L with hP
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  have hn : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
  have hn' : (⌈P⌉₊ : ℝ) < P + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnpos : (0 : ℝ) < ⌈P⌉₊ := by linarith
  have bound_monotone_exponent : (⌈P⌉₊ : ℝ) ≤ x ^ (h₀ + 1) := by linarith
  have hneg : x ^ (-h₀) = 1 / x ^ h₀ := by rw [Real.rpow_neg hx0.le, one_div]
  have hneg1 : x ^ (-(h₀ + 1)) = 1 / x ^ (h₀ + 1) := by rw [Real.rpow_neg hx0.le, one_div]
  have pow_pow_pos : 0 < x ^ (h₀ + 1) := Real.rpow_pos_of_pos hx0 _
  have h_pos_8 : 0 < x ^ h₀ := Real.rpow_pos_of_pos hx0 _
  have l_pos : 0 ≤ L := by linarith
  have hle : truncated_scale h₀ x ≤ x ^ (-h₀) := by
    rw [reduce_polynomial_identity_to_S, hneg]
    calc L / (⌈P⌉₊ : ℝ) ≤ L / P := div_le_div_of_nonneg_left l_pos (by linarith) hn
      _ = 1 / x ^ h₀ := by rw [hP]; field_simp
  refine ⟨h1, ?_, hle, le_trans hle hb'.le, Nat.one_le_ceil_iff.2 (by linarith), bound_monotone_exponent⟩
  rw [reduce_polynomial_identity_to_S, hneg1]
  calc 1 / x ^ (h₀ + 1) ≤ L / x ^ (h₀ + 1) := div_le_div_of_nonneg_right hL pow_pow_pos.le
    _ ≤ L / (⌈P⌉₊ : ℝ) := div_le_div_of_nonneg_left l_pos hnpos bound_monotone_exponent

theorem asymptotic_polynomial_inequalities {d β a' h₀ integral_valuation_lift c : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) (h_divisibility_2 : 0 ≤ integral_valuation_lift)
    (hc : 3 * |a'| + 5 ≤ c) (hh₀ : 0 < h₀) : ∀ᶠ x : ℝ in atTop, ∀ N : ℝ, 2 * x ^ (|a'| + 1) ≤ N →
      N ≤ 4 * x ^ (|a'| + 1) + 4 →
      d * (Real.log x / β + 1) ≤ x ∧ d * (Real.log x / β + 1) ≤ N ∧
      d * (Real.log x / β + 1) * N ^ 2 * (1 + integral_valuation_lift) * (2 * Real.log x * x ^ a' + 1) ≤
        x ^ (3 * |a'| + h₀ + 8) ∧
      d * (Real.log x / β + 1) * N ^ 2 * (1 + integral_valuation_lift) * x ^ a' ≤ x ^ c ∧
      Real.log x / x + (1 + d * (Real.log x / β + 1) * integral_valuation_lift) / Real.sqrt x ≤ 1 := by
  set a := |a'| with ha
  have ha0 : 0 ≤ a := abs_nonneg a'
  set D := d / β + d with hD
  have hD0 : 0 ≤ D := add_nonneg (div_nonneg hd hβ.le) hd
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    log_le_power_eventually D 1 one_pos,
    polylog_le_power_eventually (192 * D * (1 + integral_valuation_lift)) (3 * a + 2) (3 * a + h₀ + 8) 2 (by linarith),
    polylog_le_power_eventually (64 * D * (1 + integral_valuation_lift)) (3 * a + 2) c 1 (by linarith),
    log_le_power_eventually 2 1 one_pos,
    log_le_power_eventually (2 + 2 * D * integral_valuation_lift) (1 / 2) (by norm_num)] with x h1 hL hM h3 h4 h5 reduction_coordinate_height_dichotomy
  intro N hN1 hN2
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one] at hM h5
  simp only [pow_one] at h4
  set L := Real.log x with hessian_def
  have l_pos : 0 ≤ L := by linarith
  have place_log_norm_bound : d * (L / β + 1) ≤ D * L := by
    have e : d * (L / β + 1) = d / β * L + d := by ring
    rw [e, hD]; nlinarith [le_mul_of_one_le_right hd hL]
  have omega1_relation : 0 ≤ d * (L / β + 1) := mul_nonneg hd (by have := div_nonneg l_pos hβ.le; linarith)
  have hxa : 1 ≤ x ^ a := Real.one_le_rpow h1.le ha0
  have x1_div_a_le_s : x ≤ x ^ (a + 1) := by
    have := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : (1 : ℝ) ≤ a + 1)
    rwa [Real.rpow_one] at this
  have h_n1_upper_bound : N ≤ 8 * x ^ (a + 1) := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_n2_applied : N ^ 2 ≤ 64 * (x ^ (a + 1) * x ^ (a + 1)) := by nlinarith
  have h_x_eq_const : x ^ a' ≤ x ^ a := Real.rpow_le_rpow_of_exponent_le h1.le (le_abs_self a')
  have h_rpow_nonneg_9 : 0 ≤ x ^ a' := Real.rpow_nonneg hx0.le a'
  have house_pow_le_pow_house : x ^ (3 * a + 2) = x ^ (a + 1) * x ^ (a + 1) * x ^ a := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have hDL : 0 ≤ D * L := mul_nonneg hD0 l_pos
  have log_height_nonneg : 0 ≤ 64 * (x ^ (a + 1) * x ^ (a + 1)) := by nlinarith
  have e1 : d * (L / β + 1) * N ^ 2 ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) :=
    mul_le_mul place_log_norm_bound h_n2_applied (sq_nonneg N) hDL
  have valuation_eq_one_2 : 0 ≤ 1 + integral_valuation_lift := by linarith
  have r_nonneg : 0 ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + integral_valuation_lift) :=
    mul_nonneg (mul_nonneg hDL log_height_nonneg) valuation_eq_one_2
  have e2 : d * (L / β + 1) * N ^ 2 * (1 + integral_valuation_lift) ≤
      D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + integral_valuation_lift) :=
    mul_le_mul_of_nonneg_right e1 valuation_eq_one_2
  have eval_rename_sum_inr_eq_aeval_map : 2 * L * x ^ a' + 1 ≤ 3 * L * x ^ a := by
    nlinarith [mul_le_mul_of_nonneg_left h_x_eq_const (by linarith : (0 : ℝ) ≤ 2 * L),
      mul_le_mul hL hxa zero_le_one l_pos]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · calc d * (L / β + 1) * N ^ 2 * (1 + integral_valuation_lift) * (2 * L * x ^ a' + 1)
        ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + integral_valuation_lift) * (3 * L * x ^ a) :=
          mul_le_mul e2 eval_rename_sum_inr_eq_aeval_map (by positivity) r_nonneg
      _ = 192 * D * (1 + integral_valuation_lift) * (x ^ (3 * a + 2) * L ^ 2) := by rw [house_pow_le_pow_house]; ring
      _ ≤ _ := h3
  · calc d * (L / β + 1) * N ^ 2 * (1 + integral_valuation_lift) * x ^ a'
        ≤ D * L * (64 * (x ^ (a + 1) * x ^ (a + 1))) * (1 + integral_valuation_lift) * x ^ a :=
          mul_le_mul e2 h_x_eq_const h_rpow_nonneg_9 r_nonneg
      _ = 64 * D * (1 + integral_valuation_lift) * (x ^ (3 * a + 2) * L) := by rw [house_pow_le_pow_house]; ring
      _ ≤ _ := h4
  · have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have hA : L / x ≤ 1 / 2 := by rw [div_le_iff₀ hx0]; linarith
    have h_one_le_mul : d * (L / β + 1) * integral_valuation_lift ≤ D * L * integral_valuation_lift := mul_le_mul_of_nonneg_right place_log_norm_bound h_divisibility_2
    have h_irred_poly : 0 ≤ D * integral_valuation_lift := mul_nonneg hD0 h_divisibility_2
    rw [← Real.sqrt_eq_rpow] at reduction_coordinate_height_dichotomy
    have hB : (1 + d * (L / β + 1) * integral_valuation_lift) / Real.sqrt x ≤ 1 / 2 := by
      have e : (2 + 2 * D * integral_valuation_lift) * L = 2 * L + 2 * (D * L * integral_valuation_lift) := by ring
      rw [div_le_iff₀ hs]; linarith
    linarith

theorem asymptotic_log_power_bounds {A ε δ integral_valuation_lift K d c : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (hδ : 0 < δ)
    (hc : |A| + 3 ≤ c) :
    ∀ᶠ x : ℝ in atTop,
      4 * Real.log x * (x ^ (-(A + 2)) + 1 / x ^ c) ≤ x ^ (-A) ∧
      K ≤ ε * Real.log x ∧ d * integral_valuation_lift * Real.log x ≤ δ / 2 * x ^ ε ∧ Real.log x ^ 2 ≤ x ^ ε ∧
      (⌈x ^ ε⌉₊ : ℝ) ≤ x ^ (0.9 : ℝ) ∧ 1 ≤ Real.log x := by
  have h_eps_lt_point9 : ε < (0.9 : ℝ) := by norm_num; linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (K / ε)),
    polylog_le_power_eventually 8 (-(A + 2)) (-A) 1 (by linarith),
    log_le_power_eventually (2 * d * integral_valuation_lift / δ) ε hε,
    polylog_le_power_eventually 1 0 ε 2 hε,
    polylog_le_power_eventually 2 ε (0.9 : ℝ) 0 h_eps_lt_point9] with x h1 hL z_sub_x_ne_zero hdc hsq h2
  have hx0 : 0 < x := by linarith
  have complexification_tensor_lift : 1 ≤ Real.log x := le_trans (le_max_left _ _) hL
  have hLK : K / ε ≤ Real.log x := le_trans (le_max_right _ _) hL
  simp only [pow_one, pow_zero, mul_one, Real.rpow_zero, one_mul] at z_sub_x_ne_zero hsq h2
  refine ⟨?_, ?_, ?_, hsq, ?_, complexification_tensor_lift⟩
  · have hc' : 1 / x ^ c ≤ x ^ (-(A + 2)) := by
      rw [one_div, ← Real.rpow_neg hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [le_abs_self A])
    have l_pos : 0 ≤ 4 * Real.log x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc' l_pos]
  · calc K = ε * (K / ε) := by field_simp
      _ ≤ ε * Real.log x := by gcongr
  · have e : d * integral_valuation_lift * Real.log x = δ / 2 * (2 * d * integral_valuation_lift / δ * Real.log x) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hdc (by positivity)
  · have hxe : 1 ≤ x ^ ε := Real.one_le_rpow h1.le hε.le
    have := Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le ε)
    linarith

theorem asymptotic_exp_ceiling_bounds {B d : ℝ} {c c' : ℕ} (hc : 3 ≤ c) (hd : 0 ≤ d) : ∀ᶠ x : ℝ in atTop,
    x ^ 2 ≤ Real.log ⌈Real.exp (x ^ 2)⌉₊ ∧ Real.log ⌈Real.exp (x ^ 2)⌉₊ ≤ 2 * x ^ 2 ∧
    d * Real.log ⌈Real.exp (x ^ 2)⌉₊ ≤ x ^ c ∧
    ∀ Y h : ℝ, Real.log Y ≤ B * Real.log x → 0 < h → h ≤ x ^ B →
      Y ^ ⌈x⌉₊ * (h * x ^ c) ^ c' ≤ ⌈Real.exp (x ^ 2)⌉₊ ∧
      10 * d * Y ^ ⌈x⌉₊ ≤ ((x ^ c) ^ (4 * c + 4))⁻¹ * ⌈Real.exp (x ^ 2)⌉₊ := by
  set K : ℝ := |B| + (c' : ℝ) * (|B| + (c : ℝ)) + 1 + ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  filter_upwards [eventually_ge_atTop (max 1 (10 * d)),
    log_le_power_eventually (2 * |B| + 2 * K) 1 one_pos, eventually_ge_atTop (2 * d)]
    with x hx h_det_norm_lower_bound h_mul_bound
  have h1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have eval_sum_result : 10 * d ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_one] at h_det_norm_lower_bound
  have hxL : x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
  set L := Real.log x with hessian_def
  have l_pos : 0 ≤ L := Real.log_nonneg h1
  set E := Real.exp (x ^ 2) with hE
  set Q : ℝ := (⌈E⌉₊ : ℝ) with hQ
  have h_adjoin_le_q : E ≤ Q := Nat.le_ceil E
  have sym_alg_map_eq : Q < E + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_e_eq_zero : 0 < E := Real.exp_pos _
  have h_log_height_nonneg_2 : 0 < Q := by linarith
  have ideal_restriction_norm_bound : x ^ 2 ≤ Real.log Q := by
    have := Real.log_le_log h_e_eq_zero h_adjoin_le_q; rwa [hE, Real.log_exp] at this
  have implies_euclidean_plane : 2 ≤ E := by
    have := Real.add_one_le_exp (x ^ 2); have : 1 ≤ x ^ 2 := one_le_pow₀ h1; linarith
  have bound_monotone_exponent : Real.log Q ≤ 2 * x ^ 2 := by
    have card_lower_bound_5 : Q ≤ Real.exp (2 * x ^ 2) := by
      rw [show 2 * x ^ 2 = x ^ 2 + x ^ 2 by ring, Real.exp_add, ← hE]
      have := mul_le_mul_of_nonneg_right implies_euclidean_plane h_e_eq_zero.le; linarith
    have := Real.log_le_log h_log_height_nonneg_2 card_lower_bound_5; rwa [Real.log_exp] at this
  have hx3 : x ^ 3 ≤ x ^ c := pow_le_pow_right₀ h1 hc
  have hdl : d * Real.log Q ≤ x ^ c := by
    have := mul_le_mul_of_nonneg_left bound_monotone_exponent hd
    have := mul_le_mul_of_nonneg_right h_mul_bound (sq_nonneg x)
    have e : x ^ 3 = x * x ^ 2 := by ring
    linarith
  refine ⟨ideal_restriction_norm_bound, bound_monotone_exponent, hdl, ?_⟩
  intro Y h hY height_bound_with_discriminant_height_and_lattice_definitions card_bound_11
  have bl_nonneg : 0 ≤ |B| * L := mul_nonneg (abs_nonneg B) l_pos
  have h_abs_bound_4 : |Y| ≤ Real.exp (|B| * L) := by
    rcases le_or_gt |Y| 1 with h_r_bound_le_qy | h_r_bound_le_qy
    · exact le_trans h_r_bound_le_qy (Real.one_le_exp bl_nonneg)
    · have hpos : 0 < |Y| := by linarith
      rw [← Real.exp_log hpos, Real.log_abs]
      exact Real.exp_le_exp.2 (le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) l_pos))
  have hn1 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
  have hA1 : Y ^ ⌈x⌉₊ ≤ Real.exp (|B| * L * (x + 1)) := by
    calc Y ^ ⌈x⌉₊ ≤ |Y ^ ⌈x⌉₊| := le_abs_self _
      _ = |Y| ^ ⌈x⌉₊ := abs_pow Y _
      _ ≤ Real.exp (|B| * L) ^ ⌈x⌉₊ := pow_le_pow_left₀ (abs_nonneg Y) h_abs_bound_4 _
      _ = Real.exp ((⌈x⌉₊ : ℝ) * (|B| * L)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (|B| * L * (x + 1)) := by
        apply Real.exp_le_exp.2
        linarith [mul_le_mul_of_nonneg_right hn1 bl_nonneg]
  have hxc : x ^ c = Real.exp ((c : ℝ) * L) := by
    rw [Real.exp_nat_mul, ← hxL]
  have hhx : h * x ^ c ≤ Real.exp ((|B| + (c : ℝ)) * L) := by
    have hh' : h ≤ Real.exp (|B| * L) := by
      calc h ≤ x ^ B := card_bound_11
        _ = Real.exp (L * B) := Real.rpow_def_of_pos hx0 B
        _ ≤ Real.exp (|B| * L) := Real.exp_le_exp.2
            (by linarith [mul_le_mul_of_nonneg_right (le_abs_self B) l_pos])
    rw [hxc, add_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le
  have term_gynjer : (h * x ^ c) ^ c' ≤ Real.exp ((c' : ℝ) * ((|B| + (c : ℝ)) * L)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (mul_pos height_bound_with_discriminant_height_and_lattice_definitions (pow_pos hx0 c)).le hhx c'
  have matrix_dim : (2 * |B| + 2 * K) * L = 2 * |B| * L + 2 * (K * L) := by ring
  have h_alg_indep_basis : 2 * |B| * L ≤ x := by linarith [mul_nonneg hK0 l_pos]
  have hKL : 2 * K * L ≤ x := by linarith [mul_nonneg hK0 l_pos]
  have product_term_definition : 2 * |B| * L * x ≤ x * x := mul_le_mul_of_nonneg_right h_alg_indep_basis hx0.le
  have zmod_two : x ≤ x * x := by linarith [mul_le_mul_of_nonneg_left h1 hx0.le]
  have hc0 : (0 : ℝ) ≤ ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ) := by positivity
  have h_ratio_bound_13 : (0 : ℝ) ≤ (c' : ℝ) * (|B| + (c : ℝ)) := by positivity
  have wronskian_valuation_bounds : (|B| + (c' : ℝ) * (|B| + (c : ℝ))) * L ≤ K * L :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) l_pos
  have G2 : (1 + |B| + ((4 * c + 4 : ℕ) : ℝ) * (c : ℝ)) * L ≤ K * L :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) l_pos
  constructor
  · calc Y ^ ⌈x⌉₊ * (h * x ^ c) ^ c'
        ≤ Real.exp (|B| * L * (x + 1)) * Real.exp ((c' : ℝ) * ((|B| + (c : ℝ)) * L)) :=
          mul_le_mul hA1 term_gynjer (pow_nonneg (mul_pos height_bound_with_discriminant_height_and_lattice_definitions (pow_pos hx0 c)).le c') (Real.exp_pos _).le
      _ = Real.exp (|B| * L * (x + 1) + (c' : ℝ) * ((|B| + (c : ℝ)) * L)) :=
          (Real.exp_add _ _).symm
      _ ≤ E := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := h_adjoin_le_q
  · have hX : 0 < (x ^ c) ^ (4 * c + 4) := pow_pos (pow_pos hx0 c) _
    rw [inv_mul_eq_div, le_div_iff₀ hX]
    have hXe : (x ^ c) ^ (4 * c + 4) = Real.exp (((4 * c + 4 : ℕ) : ℝ) * ((c : ℝ) * L)) := by
      rw [hxc, ← Real.exp_nat_mul]
    have h_witness_57 : 10 * d ≤ Real.exp L := by rw [← hxL]; exact eval_sum_result
    have h_diff_at_4 : 10 * d * Y ^ ⌈x⌉₊ ≤ Real.exp L * Real.exp (|B| * L * (x + 1)) :=
      le_trans (mul_le_mul_of_nonneg_left hA1 (by linarith))
        (mul_le_mul_of_nonneg_right h_witness_57 (Real.exp_pos _).le)
    calc 10 * d * Y ^ ⌈x⌉₊ * (x ^ c) ^ (4 * c + 4)
        ≤ Real.exp L * Real.exp (|B| * L * (x + 1)) * (x ^ c) ^ (4 * c + 4) :=
          mul_le_mul_of_nonneg_right h_diff_at_4 hX.le
      _ = Real.exp (L + |B| * L * (x + 1) + ((4 * c + 4 : ℕ) : ℝ) * ((c : ℝ) * L)) := by
          rw [hXe, ← Real.exp_add, ← Real.exp_add]
      _ ≤ E := Real.exp_le_exp.2 (by linarith)
      _ ≤ Q := h_adjoin_le_q

end spectral_character_approximation.prime_sum_bounded_measurable
