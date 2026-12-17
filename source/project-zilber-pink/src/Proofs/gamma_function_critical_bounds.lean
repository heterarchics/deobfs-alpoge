import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

private lemma norm_gamma_conjugate_eq (z : ℂ) : ‖Gamma ((starRingEnd ℂ) z)‖ = ‖Gamma z‖ := by
  rw [Gamma_conj, Complex.norm_conj]

private lemma norm_pi_pow_eq (w : ℂ) : ‖(Real.pi : ℂ) ^ w‖ = Real.pi ^ w.re :=
  norm_cpow_eq_rpow_re_of_pos Real.pi_pos w

private lemma norm_two_pi_pow_eq (w : ℂ) : ‖(2 * (Real.pi : ℂ)) ^ w‖ = (2 * Real.pi) ^ w.re := by
  have h : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  exact norm_cpow_eq_rpow_re_of_pos (by positivity) w

theorem real_gamma_bound_on_critical_line {s : ℂ} (hs : s.re = -1 / 2) :
    ‖Gammaℝ (1 - s)‖ ≤ (1 + ‖s‖) * ‖Gammaℝ s‖ := by
  have h1 : (1 - s) / 2 = (starRingEnd ℂ) (s / 2) + 1 := by
    apply Complex.ext <;> simp [hs, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  have h0 : (starRingEnd ℂ) (s / 2) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs, map_ofNat, Complex.div_ofNat_re] at this
  have hG : Gamma ((1 - s) / 2) = (starRingEnd ℂ) (s / 2) * Gamma ((starRingEnd ℂ) (s / 2)) := by
    rw [h1, Gamma_add_one _ h0]
  rw [Gammaℝ_def, Gammaℝ_def, norm_mul, norm_mul, norm_pi_pow_eq, norm_pi_pow_eq, hG, norm_mul,
    norm_gamma_conjugate_eq, Complex.norm_conj]
  have e1 : (-(1 - s) / 2).re = -3 / 4 := by simp [hs]; norm_num
  have e2 : (-s / 2).re = 1 / 4 := by simp [hs]; norm_num
  rw [e1, e2]
  have hp : Real.pi ^ (-3 / 4 : ℝ) ≤ Real.pi ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
  have hn : ‖s / 2‖ ≤ 1 + ‖s‖ := by
    rw [norm_div]; simp; linarith [norm_nonneg s]
  have h_min_spec := norm_nonneg (Gamma (s / 2))
  calc Real.pi ^ (-3 / 4 : ℝ) * (‖s / 2‖ * ‖Gamma (s / 2)‖)
      ≤ Real.pi ^ (1 / 4 : ℝ) * ((1 + ‖s‖) * ‖Gamma (s / 2)‖) := by gcongr
    _ = (1 + ‖s‖) * (Real.pi ^ (1 / 4 : ℝ) * ‖Gamma (s / 2)‖) := by ring

theorem real_gamma_shifted_bound_on_critical_line {s : ℂ} (hs : s.re = -1 / 2) :
    ‖Gammaℝ (1 - s + 1)‖ ≤ (1 + ‖s‖) * ‖Gammaℝ (s + 1)‖ := by
  have h1 : (1 - s + 1) / 2 = (starRingEnd ℂ) ((s + 1) / 2) + 1 := by
    apply Complex.ext <;> simp [hs, map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]; norm_num
  have h0 : (starRingEnd ℂ) ((s + 1) / 2) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs, map_ofNat, Complex.div_ofNat_re] at this
    norm_num at this
  have hG : Gamma ((1 - s + 1) / 2) =
      (starRingEnd ℂ) ((s + 1) / 2) * Gamma ((starRingEnd ℂ) ((s + 1) / 2)) := by
    rw [h1, Gamma_add_one _ h0]
  rw [Gammaℝ_def, Gammaℝ_def, norm_mul, norm_mul, norm_pi_pow_eq, norm_pi_pow_eq, hG, norm_mul,
    norm_gamma_conjugate_eq, Complex.norm_conj]
  have e1 : (-(1 - s + 1) / 2).re = -5 / 4 := by simp [hs]; norm_num
  have e2 : (-(s + 1) / 2).re = -1 / 4 := by simp [hs]; norm_num
  rw [e1, e2]
  have hp : Real.pi ^ (-5 / 4 : ℝ) ≤ Real.pi ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
  have hn : ‖(s + 1) / 2‖ ≤ 1 + ‖s‖ := by
    rw [norm_div]
    have := norm_add_le s 1
    simp at this ⊢
    linarith [norm_nonneg s]
  have h_min_spec := norm_nonneg (Gamma ((s + 1) / 2))
  calc Real.pi ^ (-5 / 4 : ℝ) * (‖(s + 1) / 2‖ * ‖Gamma ((s + 1) / 2)‖)
      ≤ Real.pi ^ (-1 / 4 : ℝ) * ((1 + ‖s‖) * ‖Gamma ((s + 1) / 2)‖) := by gcongr
    _ = (1 + ‖s‖) * (Real.pi ^ (-1 / 4 : ℝ) * ‖Gamma ((s + 1) / 2)‖) := by ring

theorem complex_gamma_bound_on_critical_line {s : ℂ} (hs : s.re = -1 / 2) :
    ‖Gammaℂ (1 - s)‖ ≤ (1 + ‖s‖) ^ 2 * ‖Gammaℂ s‖ := by
  have h1 : 1 - s = (starRingEnd ℂ) s + 1 + 1 := by
    apply Complex.ext <;> simp [hs]; norm_num
  have h0 : (starRingEnd ℂ) s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have k_nonneg : (starRingEnd ℂ) s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
    norm_num at this
  have hG : Gamma (1 - s) =
      ((starRingEnd ℂ) s + 1) * ((starRingEnd ℂ) s * Gamma ((starRingEnd ℂ) s)) := by
    rw [h1, Gamma_add_one _ k_nonneg, Gamma_add_one _ h0]
  rw [Gammaℂ_def, Gammaℂ_def, norm_mul, norm_mul, norm_mul, norm_mul, norm_two_pi_pow_eq,
    norm_two_pi_pow_eq, hG, norm_mul, norm_mul, norm_gamma_conjugate_eq, Complex.norm_conj]
  have e1 : (-(1 - s)).re = -3 / 2 := by simp [hs]; norm_num
  have e2 : (-s).re = 1 / 2 := by simp [hs]; norm_num
  rw [e1, e2]
  have hp : (2 * Real.pi) ^ (-3 / 2 : ℝ) ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
  have hn1 : ‖(starRingEnd ℂ) s + 1‖ ≤ 1 + ‖s‖ := by
    have := norm_add_le ((starRingEnd ℂ) s) 1
    rw [Complex.norm_conj] at this
    simp at this
    linarith
  have quadratic_form_real_part_nonnegativity : ‖s‖ ≤ 1 + ‖s‖ := by linarith
  have h_min_spec := norm_nonneg (Gamma s)
  have h2 : (0 : ℝ) ≤ ‖(2 : ℂ)‖ := norm_nonneg _
  calc ‖(2 : ℂ)‖ * (2 * Real.pi) ^ (-3 / 2 : ℝ) *
        (‖(starRingEnd ℂ) s + 1‖ * (‖s‖ * ‖Gamma s‖))
      ≤ ‖(2 : ℂ)‖ * (2 * Real.pi) ^ (1 / 2 : ℝ) * ((1 + ‖s‖) * ((1 + ‖s‖) * ‖Gamma s‖)) := by
        gcongr
    _ = (1 + ‖s‖) ^ 2 * (‖(2 : ℂ)‖ * (2 * Real.pi) ^ (1 / 2 : ℝ) * ‖Gamma s‖) := by ring

theorem completed_gamma_bound_on_critical_line {K : Type*} [Field K] [NumberField K]
    (A : Finset {v : InfinitePlace K // v.IsReal}) {s : ℂ} (hs : s.re = -1 / 2) :
    ‖partial_gamma_factor A (1 - s)‖ ≤ (1 + ‖s‖) ^ Module.finrank ℚ K * ‖partial_gamma_factor A s‖ := by
  have ha := real_gamma_bound_on_critical_line hs
  have hb := real_gamma_shifted_bound_on_critical_line hs
  have hc := complex_gamma_bound_on_critical_line hs
  have hk : A.card ≤ nrRealPlaces K := by
    classical
    convert Finset.card_le_univ A
  have hr := card_add_two_mul_card_eq_rank (K := K)
  simp only [partial_gamma_factor, norm_mul, norm_pow]
  calc ‖Gammaℝ (1 - s)‖ ^ (nrRealPlaces K - A.card) * ‖Gammaℝ (1 - s + 1)‖ ^ A.card *
        ‖Gammaℂ (1 - s)‖ ^ nrComplexPlaces K
      ≤ ((1 + ‖s‖) * ‖Gammaℝ s‖) ^ (nrRealPlaces K - A.card) *
        ((1 + ‖s‖) * ‖Gammaℝ (s + 1)‖) ^ A.card *
        ((1 + ‖s‖) ^ 2 * ‖Gammaℂ s‖) ^ nrComplexPlaces K := by gcongr
    _ = (1 + ‖s‖) ^ (nrRealPlaces K - A.card + A.card + 2 * nrComplexPlaces K) *
        (‖Gammaℝ s‖ ^ (nrRealPlaces K - A.card) * ‖Gammaℝ (s + 1)‖ ^ A.card *
          ‖Gammaℂ s‖ ^ nrComplexPlaces K) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]; ring
    _ = (1 + ‖s‖) ^ Module.finrank ℚ K *
        (‖Gammaℝ s‖ ^ (nrRealPlaces K - A.card) * ‖Gammaℝ (s + 1)‖ ^ A.card *
          ‖Gammaℂ s‖ ^ nrComplexPlaces K) := by rw [Nat.sub_add_cancel hk, hr]

end mellin_transform_zeta

end invariant_function_structure
