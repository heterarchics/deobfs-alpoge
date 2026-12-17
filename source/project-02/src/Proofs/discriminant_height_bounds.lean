import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace no_counterexample_general

theorem discr_eq_one_of_rank_one (F : Type) [Field F] [NumberField F] (h : finrank ℚ F = 1) :
    NumberField.discr F = 1 := by
  have hb : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  let f : ℚ ≃ₐ[ℚ] F :=
    ((Algebra.botEquiv ℚ F).symm.trans (Subalgebra.equivOfEq _ _ hb)).trans Subalgebra.topEquiv
  rw [← NumberField.discr_eq_discr_of_algEquiv ℚ f, Rat.numberField_discr]

theorem log_discriminant_nonneg_lift_growth_bounds (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs h
  exact_mod_cast this

theorem log_height_lower_bound_discriminant_height_bounds (u : ℚ) (n : ℕ) (hn : 0 < n) :
    logHeight₁ u - 2 * Real.log 2 - logHeight₁ (3 : ℚ) ≤
      logHeight₁ ((u - 3) ^ n + 1) := by
  have hw : totalWeight ℚ = 1 := by rw [totalWeight_eq_finrank, Module.finrank_self]
  have h1 := logHeight₁_add_le (u - 3) (3 : ℚ)
  have h2 := logHeight₁_sub_le ((u - 3) ^ n + 1) (1 : ℚ)
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel_right, logHeight₁_pow, logHeight₁_one] at h2
  rw [hw] at h1 h2
  have h0 := zero_le_logHeight₁ (u - 3)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h1 h2
  nlinarith

theorem den_is_square_of_shifted_power (u : ℚ) (n : ℕ) (h : IsSquare u.den) :
    IsSquare ((u - 3) ^ n + 1).den := by
  have : ((u - 3) ^ n + 1).den = u.den ^ n := by
    rw [show ((u - 3) ^ n + 1 : ℚ) = (u - 3) ^ n + ((1 : ℤ) : ℚ) by simp, Rat.add_intCast_den,
      Rat.den_pow, Rat.sub_ofNat_den]
  rw [this]
  exact h.pow n

end no_counterexample_general

theorem extended_structure_implies_no_counterexample : fin_condition := by
  intro hb h_is_unit_diff g r hg hr β hβ α B hF
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨s, hs⟩ := h_is_unit_diff n r α β B hn hF
  set β' := max β 0 with hβ'
  have beta_lt_one : β' < 1 := max_lt hβ one_pos
  have beta_nonneg : 0 ≤ β' := le_max_right _ _
  set T := (2 * |s| + 2) / (1 - β') with hT
  have valuation_subring_integral_2 : 0 ≤ T := div_nonneg (by positivity) (by linarith)
  obtain ⟨⟨u, v, frame_derivative_formula, huv, hsq, hM⟩, -⟩ :=
    hb.h_unbounded_cubic_2 (T + 1 + 2 * Real.log 2 + logHeight₁ (3 : ℚ))
  set z : ℚ := (u - 3) ^ n + 1 with hz
  have h_eval_vanishes : T + 1 ≤ logHeight₁ z := by
    have := no_counterexample_general.log_height_lower_bound_discriminant_height_bounds u n hn
    linarith
  have norm_nonneg_z : z ≠ 0 := by
    intro h0
    rw [h0, logHeight₁_zero] at h_eval_vanishes
    linarith
  obtain ⟨F, _, _, θ, hθ, hgen, total_coeff_degree, h_approx_bound_16⟩ := hb.number_field_from_adjoin_construction z 2 two_pos
  have h_siegel_exists : θ ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hθ
    exact norm_nonneg_z (by exact_mod_cast hθ.symm)
  have key := hs F (u : F) (v : F) θ (total_coeff_degree.trans hr) (by exact_mod_cast frame_derivative_formula) h_siegel_exists
    (by exact_mod_cast congrArg (fun q : ℚ => (q : F)) huv)
    (by rw [hθ, hz]; simp [frame_implies_derivative_nonvanishing, map_ofNat])
  have hd := no_counterexample_general.log_discriminant_nonneg_lift_growth_bounds F
  have v_le_bound_expr : logHeight₁ θ ≤ β' * Real.log |(NumberField.discr F : ℝ)| + s :=
    key.trans (by gcongr; exact le_max_left _ _)
  have hTm : T * (1 - β') = 2 * |s| + 2 := div_mul_cancel₀ _ (by linarith)
  have hs1 : s ≤ |s| := le_abs_self s
  have moller_column_decomposition : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases (show finrank ℚ F = 1 ∨ finrank ℚ F = 2 by omega) with h1 | h2
  · rw [no_counterexample_general.discr_eq_one_of_rank_one F h1] at v_le_bound_expr
    rw [h1] at h_approx_bound_16
    simp only [Int.cast_one, abs_one, Real.log_one, mul_zero, zero_add] at v_le_bound_expr
    push_cast at h_approx_bound_16
    nlinarith
  · have hq := hb.poly_x2_minus_3x_plus_1 F θ z hgen hθ (no_counterexample_general.den_is_square_of_shifted_power u n hsq) h2
    rw [h2] at h_approx_bound_16
    push_cast at h_approx_bound_16
    have h3 : β' * Real.log |(NumberField.discr F : ℝ)| ≤ β' * (logHeight₁ z + 2) :=
      mul_le_mul_of_nonneg_left hq beta_nonneg
    have h4 : (1 - β') * (T + 1) ≤ (1 - β') * logHeight₁ z :=
      mul_le_mul_of_nonneg_left h_eval_vanishes (by linarith)
    nlinarith [abs_nonneg s]

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
