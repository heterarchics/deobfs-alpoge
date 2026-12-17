module
public import Proofs.diophantine_weierstrass_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

private theorem discriminant_bound_by_c4_c6_valuation_height_bounds_5_3 (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have reduction_coordinate_height_dichotomy := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have double_poly_map := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private theorem map_c4_c6_formula (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private theorem norm_discriminant_cast (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private theorem log_one_plus_t_bound {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    log (1 + t) ≤ ε * (1 + t) - 1 - log ε := by
  have h := log_le_sub_one_of_pos (mul_pos hε (by linarith : (0 : ℝ) < 1 + t))
  rw [log_mul hε.ne' (by linarith)] at h
  linarith

private theorem Faltings_height_lower_bound (h_last_component_9 : archimedean_height_power_inequality) (C₀ : ℝ)
    (hC₀ : ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
      complex_archimedean_height_factor W ≤ C₀ * curve_invariant_max_norm W ^ (-(1 / 6 : ℝ)) * (1 + log (curve_invariant_max_norm W / ‖W.Δ‖)))
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 ≤ log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ∧
      log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) / 12 - 1 / 2 * log C₀ -
          1 / 2 * log (1 + log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ)))) ≤
        integral_height_integer_curve W := by
  have hM := discriminant_bound_by_c4_c6_valuation_height_bounds_5_3 W
  have abs_disc_ge_one : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have map_c4_c6 := map_c4_c6_formula W
  have h_norm_disc_cast := norm_discriminant_cast W
  unfold integral_height_integer_curve
  set lexicographic_value_group := W.map (Int.castRingHom ℂ) with h_lex_group_def
  set S := curve_invariant_max_norm lexicographic_value_group with hS
  have hS1 : 1 ≤ S := by rw [map_c4_c6]; exact_mod_cast abs_disc_ge_one.trans hM
  have hS0 : 0 < S := by linarith
  have h_delta_norm_ge_one : 1 ≤ ‖lexicographic_value_group.Δ‖ := by rw [h_norm_disc_cast]; exact_mod_cast abs_disc_ge_one
  have h_delta_bound_12 : ‖lexicographic_value_group.Δ‖ ≤ S := by rw [h_norm_disc_cast, map_c4_c6]; exact_mod_cast hM
  have delta_nonzero : lexicographic_value_group.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h_delta_norm_ge_one
    linarith
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have h_poly_coeff_nonneg : 0 < complex_archimedean_height_factor lexicographic_value_group := lt_of_lt_of_le hp (h_last_component_9 lexicographic_value_group delta_nonzero)
  have hs0 : 0 ≤ log S := log_nonneg hS1
  have integral_valued_implies_bounded_denominator : 1 ≤ S / ‖lexicographic_value_group.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have zero_character_bounded_denominator : 0 ≤ log (S / ‖lexicographic_value_group.Δ‖) := log_nonneg integral_valued_implies_bounded_denominator
  have hqs : log (S / ‖lexicographic_value_group.Δ‖) ≤ log S := log_le_log (by linarith) (div_le_self hS0.le h_delta_norm_ge_one)
  have lex_value_group := hC₀ lexicographic_value_group delta_nonzero
  have valuation_compat_3 : 0 < C₀ := by
    by_contra hlt
    have hneg : C₀ ≤ 0 := not_lt.mp hlt
    have : C₀ * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖lexicographic_value_group.Δ‖)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hp.le) (by linarith)
    linarith
  have height_log_bound_2 : log (complex_archimedean_height_factor lexicographic_value_group) ≤ log C₀ + -(1 / 6) * log S + log (1 + log S) := by
    calc log (complex_archimedean_height_factor lexicographic_value_group) ≤ log (C₀ * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖lexicographic_value_group.Δ‖))) :=
          log_le_log h_poly_coeff_nonneg lex_value_group
      _ = log C₀ + -(1 / 6) * log S + log (1 + log (S / ‖lexicographic_value_group.Δ‖)) := by
          rw [log_mul (mul_pos valuation_compat_3 hp).ne' (by linarith), log_mul valuation_compat_3.ne' hp.ne',
            log_rpow hS0]
      _ ≤ log C₀ + -(1 / 6) * log S + log (1 + log S) := by
          have := log_le_log (by linarith) (by linarith : 1 + log (S / ‖lexicographic_value_group.Δ‖) ≤ 1 + log S)
          linarith
  exact ⟨hs0, by linarith⟩

private theorem height_lower_bound_via_c (W : WeierstrassCurve ℤ) (c : ℕ) (hc : 0 < c)
    (h_c_sq_bound : (c : ℤ) ^ 2 ≤ 2 * |W.c₄|) :
    6 * log c - log 8 ≤ log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) := by
  have map_c4_c6 := map_c4_c6_formula W
  have hcR : ((c : ℝ)) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast h_c_sq_bound
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have reduction_coordinate_height_dichotomy : ((c : ℝ) ^ 2) ^ 3 ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hcR 3
  have hm : |(W.c₄ : ℝ)| ^ 3 ≤ curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
    rw [map_c4_c6]
    have := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
    exact_mod_cast this
  have hle : (c : ℝ) ^ 6 ≤ 8 * curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
    have : ((c : ℝ) ^ 2) ^ 3 = (c : ℝ) ^ 6 := by ring
    have h2 : (2 * |(W.c₄ : ℝ)|) ^ 3 = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
    linarith
  have hS0 : 0 < curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
    have : 0 < (c : ℝ) ^ 6 := by positivity
    linarith
  have := log_le_log (by positivity) hle
  rw [log_pow, log_mul (by norm_num) hS0.ne'] at this
  push_cast at this
  linarith

theorem main_result_127 : main_implication_chain_valuation_height_bounds_5_2 := by
  intro h_up h_last_component_9 hUp η hη a b c ha hb hab habc
  set ε : ℝ := η / (6 * (2 + η)) with hε
  have hε0 : 0 < ε := by positivity
  set K : ℝ := 1 / 2 * log (1152 * π) + ε / 2 - 1 / 2 - 1 / 2 * log ε with hK
  obtain ⟨W, hΔ, exists_orthogonal_nilpotent_element, -, h_c_sq_bound, h_nilpotent_3⟩ := h_up a b c ha hb hab habc
  refine ⟨W, hΔ, exists_orthogonal_nilpotent_element, h_nilpotent_3, ?_⟩
  obtain ⟨hs0, hh⟩ := Faltings_height_lower_bound h_last_component_9 (1152 * π) hUp W hΔ
  have hc : 0 < c := by omega
  have imag_lower_bound := height_lower_bound_via_c W c hc h_c_sq_bound
  set t := log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) with ht
  have hl := log_one_plus_t_bound hε0 hs0
  have hk : (2 + η) * (1 / 12 - ε / 2) = 1 / 6 := by
    rw [hε]
    field_simp
    ring
  have h_linear_map_2 : (1 / 12 - ε / 2) * t - K ≤ integral_height_integer_curve W := by
    rw [hK]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left h_linear_map_2 (by linarith : (0 : ℝ) ≤ 2 + η)
  have heq : (2 + η) * ((1 / 12 - ε / 2) * t - K) = t / 6 - (2 + η) * K := by
    rw [mul_sub, ← mul_assoc, hk]
    ring
  rw [heq] at hmul
  linarith

end valuation_height_bounds_4
