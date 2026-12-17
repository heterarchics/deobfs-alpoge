module
public import Proofs.faltings_height_weierstrass

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds NumberField Real Module

private lemma delta_over_36_plus_5delta_positive {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma delta_over_36_plus_5delta_lt_one_fifth {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma bound_manipulation_lemma {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne'] at h
  nlinarith

private lemma coefficient_identity_valuation_height_bounds_5_2 {δ : ℝ} (hδ : 0 < δ) :
    (36 + 5 * δ) / 6 * (1 + δ / (36 + 5 * δ)) = 6 + δ := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  field_simp
  ring

private lemma discriminant_log_nonneg_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma j_invariant_not_zero_or_one_valuation_height_bounds_5_2 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (reduction_coordinate_height_dichotomy : W.c₆ ≠ 0) :
    j_invariant_variant W / 1728 ≠ 0 ∧ j_invariant_variant W / 1728 ≠ 1 := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h_1728_ne_zero, fun h => reduction_coordinate_height_dichotomy ?_⟩
  rw [j_invariant_variant, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h_1728_ne_zero)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma height_bound_via_pointwise_estimate {F : Type} [Field F] [NumberField F] (hN : conjecture_height_inequality_epsilon)
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hx : ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + δ / (36 + 5 * δ)) * normalized_varying_places_height x + c) :
    faltings_height_valuation_height_bounds_5_3 W ≤ (6 + δ) * (conductor_height_valuation_height_bounds_5 W + 9) + (36 + 5 * δ) / 6 * c := by
  have hB : -(1 + δ / (36 + 5 * δ)) * log 2 ≤ c := by
    have h0 : 0 ≤ (1 + δ / (36 + 5 * δ)) * log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  apply bound_manipulation_lemma hδ
  exact hN F W _ c hW (delta_over_36_plus_5delta_positive hδ) (delta_over_36_plus_5delta_lt_one_fifth hδ) hB fun h4 reduction_coordinate_height_dichotomy =>
    hx _ (j_invariant_not_zero_or_one_valuation_height_bounds_5_2 W hW h4 reduction_coordinate_height_dichotomy).1 (j_invariant_not_zero_or_one_valuation_height_bounds_5_2 W hW h4 reduction_coordinate_height_dichotomy).2

private lemma lemma_n_u_implies_s (hN : conjecture_height_inequality_epsilon) (hU : separating_polynomial_property_bounded_degree_variety_conjectures) : faltings_height_upper_bound_prop := by
  intro δ hδ d
  obtain ⟨A, hA⟩ := hU _ (delta_over_36_plus_5delta_positive hδ) d
  refine ⟨9 * (6 + δ) + (36 + 5 * δ) / 6 * max A 0, fun F _ _ hd W hW => ?_⟩
  have hD := discriminant_log_nonneg_valuation_height_bounds_5 F
  have hm : A ≤ max A 0 := le_max_left A 0
  have hm0 : 0 ≤ max A 0 := le_max_right A 0
  have hc : 0 ≤ max A 0 * (1 + log |(discr F : ℝ)|) := mul_nonneg hm0 (by linarith)
  have h := height_bound_via_pointwise_estimate hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA F hd x hx0 hx1
    have h2 : A * (1 + log |(discr F : ℝ)|) ≤ max A 0 * (1 + log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right hm (by linarith)
    linarith
  have h_sub_ne_zero : 9 * (6 + δ) ≤ 9 * (6 + δ) * (1 + log |(discr F : ℝ)|) := by nlinarith
  linarith

private lemma lemma_n_u2_implies_s2 (hN : conjecture_height_inequality_epsilon) (hU : uniform_height_bound_exists_diophantine_approximation_height_bounds) :
    faltings_height_upper_bound_normalized := by
  intro δ hδ d
  obtain ⟨C, hC⟩ := hU _ (delta_over_36_plus_5delta_positive hδ) d
  refine ⟨9 * (6 + δ) + (36 + 5 * δ) / 6 * max C 0, fun F _ _ hd W hW => ?_⟩
  have hD : 0 ≤ log |(discr F : ℝ)| / d :=
    div_nonneg (discriminant_log_nonneg_valuation_height_bounds_5 F) (Nat.cast_nonneg d)
  have hm : C ≤ max C 0 := le_max_left C 0
  have hm0 : 0 ≤ max C 0 := le_max_right C 0
  have he : 0 < 1 + δ / (36 + 5 * δ) := by positivity
  have hc : 0 ≤ (1 + δ / (36 + 5 * δ)) * (log |(discr F : ℝ)| / d) + max C 0 := by positivity
  have h := height_bound_via_pointwise_estimate hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hC F hd x hx0 hx1
    rw [mul_add] at h1
    linarith
  have hk : (36 + 5 * δ) / 6 * ((1 + δ / (36 + 5 * δ)) * (log |(discr F : ℝ)| / d) + max C 0) =
      (6 + δ) * (log |(discr F : ℝ)| / d) + (36 + 5 * δ) / 6 * max C 0 := by
    rw [mul_add, ← mul_assoc, coefficient_identity_valuation_height_bounds_5_2 hδ]
  rw [hk] at h
  linarith

private lemma lemma_f_s_implies_result (hF : height_bound_log_1729_valuation_height_bounds_5_3) (hS : faltings_height_upper_bound_prop) :
    opaque_height_upper_bound_half_coefficient := by
  intro δ hδ d
  obtain ⟨A, hA⟩ := hS (12 * δ) (by positivity) d
  refine ⟨(max A 0 + log 1729) / 12, fun F _ _ hd W hW => ?_⟩
  have hD := discriminant_log_nonneg_valuation_height_bounds_5 F
  have h1 := hF F W hW
  have h2 := hA F hd W hW
  have hl : 0 ≤ log (1729 : ℝ) := Real.log_nonneg (by norm_num)
  have h3 : A * (1 + log |(discr F : ℝ)|) ≤ max A 0 * (1 + log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) (by linarith)
  have h4 : log 1729 ≤ log 1729 * (1 + log |(discr F : ℝ)|) := by nlinarith
  linarith

private lemma lemma_f_s2_implies_result2 (hF : height_bound_log_1729_valuation_height_bounds_5_3) (hS : faltings_height_upper_bound_normalized) :
    opaque_height_upper_bound_normalized_form := by
  intro δ hδ d
  obtain ⟨C, hC⟩ := hS (12 * δ) (by positivity) d
  refine ⟨(C + log 1729) / 12, fun F _ _ hd W hW => ?_⟩
  have h1 := hF F W hW
  have h2 := hC F hd W hW
  linarith

public theorem conjecture_implies_conjunction_public : conjecture_implies_conjunction := by
  intro hN hF
  refine ⟨fun hU => ?_, fun hU => ?_⟩
  · have hS := lemma_n_u_implies_s hN hU
    exact ⟨hS, lemma_f_s_implies_result hF hS⟩
  · have hS := lemma_n_u2_implies_s2 hN hU
    exact ⟨hS, lemma_f_s2_implies_result2 hF hS⟩

end valuation_height_bounds_3
