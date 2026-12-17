import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem main_result_59 : rank_one_nonpositive_bound_implication := by
  intro sl_condition h_growth_conditions L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_span_ideal h_height_bound_lin l P hl hE hfP
  have := hx.closed
  by_contra hn
  push Not at hn
  set H0 := norm_of_finset K ({1, x} : Finset K) with h_alg_indep_apply
  set schwarz_lemma_monotonicity := ef K t + H0 with h_e_eq_zero
  obtain ⟨w, hwl, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l) (by rintro rfl; simp at hl)
  have h_log_height_10 : l = K ∙ w := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hwl) (by rw [finrank_span_singleton hw0, hl])).symm
  obtain ⟨M, hM⟩ := (sl_condition L Ω K t x ht hx W G ⊥ w).1 h_span_ideal.span (by simpa using hw0)
  have hst := (h_span_ideal.step ⊥ w M hM).1
  rw [bot_sup_eq, h_span_ideal.bot.1, sub_zero, ← h_log_height_10] at hst
  set a := B P P
  set b := B P schwarz_lemma_monotonicity
  set cc := B schwarz_lemma_monotonicity schwarz_lemma_monotonicity
  set β := B (ef K t) schwarz_lemma_monotonicity
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * |b| + |cc|) / a + |β| / B (ef K t) P + 1)
  have choice_I2_lower_bound : 0 ≤ (2 * |b| + |cc|) / a := div_nonneg (by positivity) hn.le
  have choice_alpha_exponential_bound : 0 ≤ |β| / B (ef K t) P := div_nonneg (abs_nonneg _) hfP.le
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have integrality_from_condition : 2 * |b| + |cc| < m * a := by
    have : (2 * |b| + |cc|) / a < m := by linarith
    rwa [div_lt_iff₀ hn] at this
  have hmf : |β| < m * B (ef K t) P := by
    have : |β| / B (ef K t) P < m := by linarith
    rwa [div_lt_iff₀ hfP] at this
  have hm0 : (0 : ℝ) < m := by linarith
  have integrality_iff_real_cast : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmN : 0 < m := by exact_mod_cast hm0
  set q : ℚ := 1 / (m : ℚ) with hq
  have hqr : (q : ℝ) = 1 / m := by rw [hq]; push_cast; ring
  have h_pow_bound_3 : ∀ X, B X (P - q • schwarz_lemma_monotonicity) = B X P - q * B X schwarz_lemma_monotonicity := fun X => by
    simp only [map_sub, map_smul, Rat.smul_def]
  have b_sub_linear : ∀ X, B (P - q • schwarz_lemma_monotonicity) X = B P X - q * B schwarz_lemma_monotonicity X := fun X => by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  have h_closed_ball_prop : B (P - q • schwarz_lemma_monotonicity) (P - q • schwarz_lemma_monotonicity) = a - 2 * q * b + q ^ 2 * cc := by
    rw [b_sub_linear, h_pow_bound_3, h_pow_bound_3, hB.symm schwarz_lemma_monotonicity P]; ring
  have hfq : B (ef K t) (P - q • schwarz_lemma_monotonicity) = B (ef K t) P - q * β := h_pow_bound_3 _
  have integral_valued_implies_bounded_denominator : (q : ℝ) * m = 1 := by rw [hqr]; field_simp
  have zero_character_bounded_denominator : (0 : ℝ) < q := by rw [hqr]; positivity
  have ceiling_quotient_formula : 0 < B (P - q • schwarz_lemma_monotonicity) (P - q • schwarz_lemma_monotonicity) := by
    rw [h_closed_ball_prop]
    have e1 : -(2 * q * b) ≥ -(2 * q * |b|) := by nlinarith [le_abs_self b]
    have e2 : (q : ℝ) ^ 2 * cc ≥ -(q * |cc|) := by
      have h3 : (q : ℝ) ≤ 1 := by nlinarith
      have h4 : (q : ℝ) ^ 2 * cc ≥ (q : ℝ) ^ 2 * (-|cc|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le cc) (by positivity)
      have h5 : (q : ℝ) ^ 2 * |cc| ≤ q * |cc| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg cc)
      linarith
    have eval_one_neg_three_sum_twelve : (q : ℝ) * (2 * |b| + |cc|) < 1 * a := by
      rw [← integral_valued_implies_bounded_denominator]; nlinarith
    nlinarith
  have degree_formula_local_embedding_approximation : 0 < B (ef K t) (P - q • schwarz_lemma_monotonicity) := by
    rw [hfq]
    have : (q : ℝ) * |β| < 1 * B (ef K t) P := by rw [← integral_valued_implies_bounded_denominator]; nlinarith
    nlinarith [le_abs_self β]
  have hP' := h_growth_conditions L Ω K t x ht hx B hB _ ceiling_quotient_formula degree_formula_local_embedding_approximation
  have h1 : algebraic_independence_bounding L Ω (c l - q • schwarz_lemma_monotonicity) := by
    have := bounded_add_valuation_module_main_theorems hE hP'
    rwa [show c l - P + (P - q • schwarz_lemma_monotonicity) = c l - q • schwarz_lemma_monotonicity by abel] at this
  have h2 : algebraic_independence_bounding L Ω ((m : ℚ) • c l - schwarz_lemma_monotonicity) := by
    have := bounded_nsmul_valuation_module_main_theorems (q := (m : ℚ)) (by positivity) h1
    rwa [smul_sub, smul_smul, hq, mul_one_div_cancel integrality_iff_real_cast, one_smul] at this
  have h_linear_map_2 : linear_constraints L Ω ((m : ℚ) • (M - D) - schwarz_lemma_monotonicity) ((m : ℚ) • c l - schwarz_lemma_monotonicity) := by
    obtain ⟨s0, hs0, h0⟩ := hst.symm
    exact linear_constraints.sub_2 ⟨s0 ^ m, pow_ne_zero _ hs0, fun V hV => by rw [valuation_nsmul_divisor, valuation_nsmul_divisor, h0 V hV, mul_pow, map_pow]⟩
      linear_constraints.rfl
  obtain ⟨s, hs0, h_in_span_2⟩ := bounded_iff_exists_valuation_bound.mp (h_linear_map_2.equivalence_implies_property_transfer h2)
  refine h_height_bound_lin w hw0 m hmN s hs0 fun V hV => ?_
  obtain ⟨u, hu⟩ := divisor_equiv_exists D V
  have hu' := divisor_equiv_iff_valuation_eq.mp hu
  have hu0 := divisor_equiv_nonzero hu
  obtain ⟨g, hg0, hg⟩ := divisor_valuation_exists_nonzero M V
  obtain ⟨τ, g_nonzero_tau, hτ⟩ := divisor_valuation_exists_nonzero (ef K t) V
  obtain ⟨ξ, xi_ne_zero, hξ⟩ := divisor_valuation_exists_nonzero H0 V
  have h_v_tau_zero : V.valuation τ ≠ 0 := by simpa using g_nonzero_tau
  have canonical_eq_scalar : V.valuation ξ ≠ 0 := by simpa using xi_ne_zero
  have injective_power_product : V.valuation g ≠ 0 := by simpa using hg0
  have hvu : V.valuation u ≠ 0 := by simpa using hu0
  have hk : V.valuation (s * (u / g) ^ m) * (V.valuation τ * V.valuation ξ) ≤ 1 := by
    have hs := h_in_span_2 V hV
    rw [valuation_sub_div, valuation_nsmul_divisor, valuation_sub_div, h_e_eq_zero, S_bound_add_le_shift, ← hg, ← hu', ← hτ, ← hξ] at hs
    rw [map_mul, map_pow, map_div₀]
    calc V.valuation s * (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ)
        ≤ (V.valuation g / V.valuation u) ^ m / (V.valuation τ * V.valuation ξ) *
            (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ) :=
          mul_le_mul_left (mul_le_mul_left hs _) _
      _ = 1 := by
        rw [div_pow, div_pow]
        simp only [div_eq_mul_inv]
        rw [show V.valuation g ^ m * (V.valuation u ^ m)⁻¹ * (V.valuation τ * V.valuation ξ)⁻¹ *
            (V.valuation u ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation τ * V.valuation ξ) =
            (V.valuation g ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation u ^ m * (V.valuation u ^ m)⁻¹) *
            ((V.valuation τ * V.valuation ξ) * (V.valuation τ * V.valuation ξ)⁻¹) by ac_rfl]
        rw [mul_inv_cancel₀ (pow_ne_zero _ injective_power_product), mul_inv_cancel₀ (pow_ne_zero _ hvu),
          mul_inv_cancel₀ (mul_ne_zero h_v_tau_zero canonical_eq_scalar), one_mul, one_mul]
  have hτ1 : 1 ≤ V.valuation τ := by rw [hτ, valuation_of_integral_closure_singleton_omega]; exact le_max_left _ _
  have h_embed_fixed : V.valuation (algebraMap Ω K t) ≤ V.valuation τ := by rw [hτ, valuation_of_integral_closure_singleton_omega]; exact le_max_right _ _
  have h_val_bound_8 : 1 ≤ V.valuation ξ := by rw [hξ, h_alg_indep_apply, valuation_of_integral_closure_pair]; exact le_max_left _ _
  have h_equiv_condition : V.valuation x ≤ V.valuation ξ := by
    rw [hξ, h_alg_indep_apply, valuation_of_integral_closure_pair]
    simpa using le_max_right (1 : V.ValueGroup) (V.valuation x)
  set y := s * (u / g) ^ m
  refine ⟨u / g, u, div_ne_zero hu0 hg0, hu, ?_, ?_, ?_, ?_⟩
  · rw [div_div_cancel₀ hu0, integral_closure_eq_unit_valuation]
    obtain ⟨z, hz, hz'⟩ := (hM.2 V hV g).mpr hg.le
    rw [Submodule.mem_bot] at hz
    simpa [hz] using hz'
  · rw [← V.valuation_le_one_iff]
    refine le_trans ?_ hk
    exact le_mul_of_one_le_right' (one_le_mul hτ1 h_val_bound_8)
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (h_embed_fixed.trans (le_mul_of_one_le_right' h_val_bound_8)) _
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (h_equiv_condition.trans (le_mul_of_one_le_left' hτ1)) _

end bounded_height_framework.scheme_height_bounds.integral_element_structure
