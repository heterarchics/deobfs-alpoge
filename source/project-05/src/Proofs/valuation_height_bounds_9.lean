module
public import Proofs.weierstrass_sequence_bounds

namespace valuation_height_bounds_4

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
  rw [hl, hr, div_le_iff₀ hpos] at h
  · rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h
    nlinarith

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

private lemma simplify_height_inequality {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((linear_formula_36m40 m : ℝ) + 1) = δ / (36 + 5 * δ) := by
  subst hδ
  unfold linear_formula_36m40
  push_cast
  field_simp
  ring

private lemma height_bound_from_constraints {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((linear_formula_3m7 m : ℝ) + 1) = 12 * δ / (36 + 5 * (12 * δ)) := by
  subst hδ
  unfold linear_formula_3m7
  push_cast
  field_simp
  ring

private lemma reciprocal_succ_nat_in_unit_interval {m : ℕ} : 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private lemma log_1729_le_8 : log (1729 : ℝ) ≤ 11 := by
  have h2 : log (1729 : ℝ) ≤ log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  have := Real.log_two_lt_d9
  push_cast at h2
  linarith

private lemma approximation_implies_property_A (hN : conjecture_height_inequality_epsilon) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d t : ℕ, extended_graph_type d (1 / ((t : ℝ) + 1)) (A d t)) :
    minimal_discriminant_height_bound_A (helper_A_seven_times_plus_twelve A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := reciprocal_succ_nat_in_unit_interval (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_det_eq_6
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := discriminant_log_nonneg_valuation_height_bounds_5 F
  set a : ℝ := (A d (linear_formula_36m40 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := height_bound_via_pointwise_estimate hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA d (linear_formula_36m40 m) F hd x hx0 hx1
    rwa [simplify_height_inequality h_det_eq_6] at h1
  have hk : (36 + 5 * δ) / 6 * (a * (1 + L)) ≤ 7 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h_sub_ne_zero : (6 + δ) * 9 ≤ 84 * (1 + L) := by nlinarith
  unfold helper_A_seven_times_plus_twelve
  push_cast
  nlinarith

private lemma approximation_implies_property_B (hN : conjecture_height_inequality_epsilon) (hF : height_bound_log_1729_valuation_height_bounds_5_3)
    (A : ℕ → ℕ → ℕ) (hA : ∀ d t : ℕ, extended_graph_type d (1 / ((t : ℝ) + 1)) (A d t)) :
    szpiro_height_bound_with_log_discriminant_coefficient (helper_A_two_times_plus_twelve A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := reciprocal_succ_nat_in_unit_interval (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_det_eq_6
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := discriminant_log_nonneg_valuation_height_bounds_5 F
  set a : ℝ := (A d (linear_formula_3m7 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := height_bound_via_pointwise_estimate hN W hW (by positivity : 0 < 12 * δ) hc fun x hx0 hx1 => by
    have h1 := hA d (linear_formula_3m7 m) F hd x hx0 hx1
    rwa [height_bound_from_constraints h_det_eq_6] at h1
  have hf := hF F W hW
  have hl := log_1729_le_8
  have hk : (36 + 5 * (12 * δ)) / 6 * (a * (1 + L)) ≤ 16 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h_sub_ne_zero : (6 + 12 * δ) * 9 + 11 ≤ 288 * (1 + L) := by nlinarith
  unfold helper_A_two_times_plus_twelve
  push_cast
  nlinarith

public theorem two_hypotheses_imply_conclusion_e : two_hypotheses_imply_conclusion_e_prop := by
  intro hN hF A hA
  exact ⟨approximation_implies_property_A hN A hA, approximation_implies_property_B hN hF A hA⟩

end valuation_height_bounds_4
