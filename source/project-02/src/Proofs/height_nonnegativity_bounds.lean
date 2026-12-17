import Proofs.root_height_complexity_bound

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial

def combined_height_function (cm int_to_rat_coe : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cm a N d + int_to_rat_coe a N d * (cm a N d + 1)

section
variable {F : Type} [Field F] [NumberField F]

private theorem height_nonneg_root_height_bounds_3 (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem mv_poly_height_nonneg {σ : Type} (P : MvPolynomial σ F) : 0 ≤ height_of_mv_polynomial P :=
  Finset.sum_nonneg fun _ _ => height_nonneg_root_height_bounds_3 _

private theorem poly_height_nonneg_root_height_bounds_3 (G : (analytic_growth_bounds F)[X]) : 0 ≤ polynomial_in_X_height G :=
  Finset.sum_nonneg fun _ _ => mv_poly_height_nonneg _

private theorem log_abs_discriminant_nonneg_root_height_bounds_3 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private theorem height_lower_bound_root_height_bounds_3 (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) :
    1 + Real.log |(discr F : ℝ)| ≤ complexity_measure_root_height_bounds_3 G α β lam := by
  unfold complexity_measure_root_height_bounds_3
  linarith [poly_height_nonneg_root_height_bounds_3 G, height_nonneg_root_height_bounds_3 α, height_nonneg_root_height_bounds_3 β, mv_poly_height_nonneg lam]

end

theorem combined_function_satisfies_property {cm int_to_rat_coe : ℕ → ℕ → ℕ → ℕ} (hm : height_approximation_statement cm) (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) :
    infinite_place_shift_bounds (combined_height_function cm int_to_rat_coe) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have h_log_height_nonneg_4 := height_lower_bound_root_height_bounds_3 G α β lam
  have hL := log_abs_discriminant_nonneg_root_height_bounds_3 F
  have moller_column_decomposition : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos
  refine ⟨moller_column_decomposition, by linarith, h_log_height_nonneg_4, ?_⟩
  have preservation : (0 : ℝ) ≤ cm a N d := Nat.cast_nonneg _
  have cq_ne_zero : (0 : ℝ) ≤ int_to_rat_coe a N d := Nat.cast_nonneg _
  have hc1 : ((combined_height_function cm int_to_rat_coe a N d : ℕ) : ℝ) = cm a N d + int_to_rat_coe a N d * (cm a N d + 1) := by
    unfold combined_height_function
    push_cast
    ring
  rcases hm a N d F hd G α β lam hD s t hst with h_j_bound_5 |
    ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_5, s', t', h_ring, h_nonvanishing_4, power_series_homogenized_eval, nonvanishing_persists, h_conjugation_transfer, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, height_zero_one_bound, h1t, bounded_integral_power_and_root, hlo, bound_monotone_exponent, hw⟩
  · left
    rw [hc1]
    nlinarith [mul_nonneg (mul_nonneg cq_ne_zero (by linarith : (0 : ℝ) ≤ cm a N d + 1)) (by linarith : (0 : ℝ) ≤ complexity_measure_root_height_bounds_3 G α β lam)]
  right
  generalize complexity_measure_root_height_bounds_3 G α β lam = weighted_max_norm at *
  have h_pos_x : 0 ≤ weighted_max_norm := by linarith
  have hΛ : 0 ≤ (cm a N d : ℝ) * weighted_max_norm := mul_nonneg preservation h_pos_x
  obtain ⟨m0, z, h_preservation_2, hm0, hz, h_log_ratio, h_upper_bound_13, h_last_15, norm_nonneg_z, hxz⟩ :=
    hq a N d F hd index_type_b_index_type_construction s' t' _ hΛ hD.a1 hD.N2 h_ring power_series_homogenized_eval height_zero_one_bound h1t bounded_integral_power_and_root hw
  have hK : ((combined_height_function cm int_to_rat_coe a N d : ℕ) : ℝ) * weighted_max_norm = cm a N d * weighted_max_norm + int_to_rat_coe a N d * (cm a N d + 1) * weighted_max_norm := by
    rw [hc1]
    ring
  have hQ : (int_to_rat_coe a N d : ℝ) * (1 + cm a N d * weighted_max_norm + Real.log |(discr F : ℝ)|) ≤ int_to_rat_coe a N d * (cm a N d + 1) * weighted_max_norm := by
    have h : 1 + cm a N d * weighted_max_norm + Real.log |(discr F : ℝ)| ≤ (cm a N d + 1) * weighted_max_norm := by linarith
    calc (int_to_rat_coe a N d : ℝ) * (1 + cm a N d * weighted_max_norm + Real.log |(discr F : ℝ)|) ≤ int_to_rat_coe a N d * ((cm a N d + 1) * weighted_max_norm) :=
          mul_le_mul_of_nonneg_left h cq_ne_zero
      _ = int_to_rat_coe a N d * (cm a N d + 1) * weighted_max_norm := by ring
  have h_log_height_nonneg_2 : 0 ≤ (int_to_rat_coe a N d : ℝ) * (cm a N d + 1) * weighted_max_norm := mul_nonneg (mul_nonneg cq_ne_zero (by linarith)) h_pos_x
  have h_cm_norm_le : (cm a N d : ℝ) * weighted_max_norm ≤ ((combined_height_function cm int_to_rat_coe a N d : ℕ) : ℝ) * weighted_max_norm := by linarith
  have h_rat_in_o : (int_to_rat_coe a N d : ℝ) * (1 + cm a N d * weighted_max_norm + Real.log |(discr F : ℝ)|) ≤
      ((combined_height_function cm int_to_rat_coe a N d : ℕ) : ℝ) * weighted_max_norm := by linarith
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_5, m0, z, h_ring, h_nonvanishing_4, fun i m => (power_series_homogenized_eval i m).trans h_cm_norm_le, nonvanishing_persists.trans h_cm_norm_le, h_conjugation_transfer.trans h_cm_norm_le,
    fun m => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat m).trans h_cm_norm_le, hm0.trans h_rat_in_o, fun i => ⟨(h_preservation_2 i).1, fun m => ((h_preservation_2 i).2.1 m).trans h_rat_in_o, (h_preservation_2 i).2.2⟩,
    fun l => ?_, ?_, ?_, h_last_15, norm_nonneg_z, height_zero_one_bound, hxz⟩
  · have hwt : 0 ≤ wt a l := by fin_cases l <;> simp [wt]
    refine (hz l).trans (mul_le_mul_of_nonneg_left ?_ hwt)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ moller_character_formula) h_log_ratio
    linarith
  · refine h_upper_bound_13.trans (mul_le_mul_of_nonneg_left ?_ moller_character_formula)
    linarith

end bounded_height_framework.D
