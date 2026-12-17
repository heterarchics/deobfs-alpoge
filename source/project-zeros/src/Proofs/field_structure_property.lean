module

public import Proofs.finite_difference_kernel
public import Proofs.dirichlet_series_kernel_analysis
public import Proofs.dirichlet_integral_identity
public import Proofs.complex_log_integral_bound
public import Proofs.shapiro_weight_smooth_cutoff

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem field_structure_implies_property (h_approx_cond_14 : additive_combinatorics_sieve.valid_smoothing_weights sh) (hD : Nonempty (analytic_input_data sh)) : smooth_sum_bound_property sh := by
  obtain ⟨D⟩ := hD
  intro K0
  obtain ⟨C1, spectrum_map_comp⟩ := main_approximation_error_bound_spectral_character_approximation h_approx_cond_14 K0
  obtain ⟨galois_ring_of_integers, implication_chain⟩ := D.integral_growth_bound
  refine ⟨120 * |C1| + |galois_ring_of_integers| + 1, fun σ ξ hξ => ?_⟩
  have xi_ne_zero : 0 < ξ := by linarith
  set h : ℝ := ξ ^ (17 / 20 : ℝ) with h_witt_eq
  have h_derivation_taylor : 1 ≤ h := Real.one_le_rpow hξ (by norm_num)
  have hh : 0 < h := by linarith
  have h_le_xi : h ≤ ξ := by
    calc h ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
      _ = ξ := Real.rpow_one ξ
  set z : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.dirichlet_series_error_term σ ξ h (2 + t * I) with hz
  set J : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.dirichlet_series_error_term σ ξ h (3 / 5 + t * I) with left_kernel_of_one_minus_eps
  have hP := D.dirichlet_has_sum_via_integral h_approx_cond_14 σ xi_ne_zero hh
  have hP' : HasSum (fun pj : ℕ × ℕ => shapiro_weight_log_prime sh σ pj * ramp_clamp_function ξ h ((pj.1 : ℝ) ^ pj.2))
      z.re := by
    have := Complex.reCLM.hasSum hP
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
    exact this
  have hzJ : z = finite_difference_integral_kernel ξ h 1 / Fintype.card G + J := D.dirichlet_integral_identity σ xi_ne_zero hh
  have beta_re_le_z_re : z.re = (ξ + h / 2) / Fintype.card G + J.re := by
    have e : finite_difference_integral_kernel ξ h 1 / (Fintype.card G : ℂ) =
        (((ξ + h / 2) / Fintype.card G : ℝ) : ℂ) := by
      rw [kernel_value_at_one hh.ne']
      push_cast
      ring
    rw [hzJ, Complex.add_re, e, Complex.ofReal_re]
  have hc := spectrum_map_comp σ ξ h z.re hξ hh h_le_xi hP'
  have hl := implication_chain σ ξ h hξ hh h_le_xi
  have hG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h5 : 0 ≤ ξ ^ (1 / 20 : ℝ) := Real.rpow_nonneg xi_ne_zero.le _
  have nonvanishing_log_representation : Real.log (2 + ξ) ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 + ξ) (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 : (2 + ξ) ^ (1 / 20 : ℝ) ≤ (3 * ξ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (3 * ξ) ^ (1 / 20 : ℝ) = (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) xi_ne_zero.le
    have h4 : (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have reduction_coordinate_height_dichotomy : (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) / (1 / 20) =
        20 * ((3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ)) := by ring
    calc Real.log (2 + ξ) ≤ (2 + ξ) ^ (1 / 20 : ℝ) / (1 / 20) := h1
      _ ≤ (3 * ξ) ^ (1 / 20 : ℝ) / (1 / 20) := (div_le_div_iff_of_pos_right (by norm_num)).2 h2
      _ ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
          rw [h3, reduction_coordinate_height_dichotomy]
          nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  have e1 : h * ξ ^ (1 / 20 : ℝ) = ξ ^ (9 / 10 : ℝ) := by
    rw [h_witt_eq, ← Real.rpow_add xi_ne_zero]
    norm_num
  have e2 : ξ ^ (8 / 5 : ℝ) / h = ξ ^ (3 / 4 : ℝ) := by
    rw [h_witt_eq, ← Real.rpow_sub xi_ne_zero]
    norm_num
  have eval_rename_sum_inr_eq_aeval_map : ξ ^ (3 / 4 : ℝ) ≤ ξ ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have bounded_rational_projection_from_linear_map : h ≤ ξ ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have hX : 0 ≤ ξ ^ (8 / 5 : ℝ) := Real.rpow_nonneg xi_ne_zero.le _
  have h_log_nonneg_59 : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  have choice_2_aI1_n1_le_k0_2T : |explicit_formula_smooth_sum sh K0 σ ξ - z.re| ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
    calc |explicit_formula_smooth_sum sh K0 σ ξ - z.re| ≤ C1 * (h + 1) * Real.log (2 + ξ) := hc
      _ ≤ |C1| * (h + 1) * Real.log (2 + ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) (by linarith))
            h_log_nonneg_59
      _ ≤ |C1| * (2 * h) * (60 * ξ ^ (1 / 20 : ℝ)) := by
          gcongr
          linarith
      _ = 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
          rw [← e1]
          ring
  have choice_a_n1_bound : |z.re - ξ / Fintype.card G| ≤ ξ ^ (9 / 10 : ℝ) + |galois_ring_of_integers| * ξ ^ (9 / 10 : ℝ) := by
    have bounded_height_and_index_main_implication : z.re - ξ / Fintype.card G = h / 2 / Fintype.card G + J.re := by
      rw [beta_re_le_z_re]
      ring
    have nonzero_weight_existence_main_implication_chains_2 : |h / 2 / Fintype.card G| ≤ h := by
      rw [abs_of_nonneg (by positivity)]
      calc h / 2 / Fintype.card G ≤ h / 2 := div_le_self (by positivity) hG
        _ ≤ h := by linarith
    have h_weight : |J.re| ≤ |galois_ring_of_integers| * ξ ^ (9 / 10 : ℝ) := by
      calc |J.re| ≤ ‖J‖ := Complex.abs_re_le_norm J
        _ ≤ galois_ring_of_integers * ξ ^ (8 / 5 : ℝ) / h := hl
        _ ≤ |galois_ring_of_integers| * ξ ^ (8 / 5 : ℝ) / h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self galois_ring_of_integers) hX) hh.le
        _ = |galois_ring_of_integers| * ξ ^ (3 / 4 : ℝ) := by rw [mul_div_assoc, e2]
        _ ≤ |galois_ring_of_integers| * ξ ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map (abs_nonneg galois_ring_of_integers)
    rw [bounded_height_and_index_main_implication]
    calc |h / 2 / Fintype.card G + J.re| ≤ |h / 2 / Fintype.card G| + |J.re| := abs_add_le _ _
      _ ≤ ξ ^ (9 / 10 : ℝ) + |galois_ring_of_integers| * ξ ^ (9 / 10 : ℝ) := add_le_add (nonzero_weight_existence_main_implication_chains_2.trans bounded_rational_projection_from_linear_map) h_weight
  calc |explicit_formula_smooth_sum sh K0 σ ξ - ξ / Fintype.card G|
      ≤ |explicit_formula_smooth_sum sh K0 σ ξ - z.re| + |z.re - ξ / Fintype.card G| := abs_sub_le _ _ _
    _ ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) + (ξ ^ (9 / 10 : ℝ) + |galois_ring_of_integers| * ξ ^ (9 / 10 : ℝ)) :=
        add_le_add choice_2_aI1_n1_le_k0_2T choice_a_n1_bound
    _ = (120 * |C1| + |galois_ring_of_integers| + 1) * ξ ^ (9 / 10 : ℝ) := by ring

end spectral_character_approximation
