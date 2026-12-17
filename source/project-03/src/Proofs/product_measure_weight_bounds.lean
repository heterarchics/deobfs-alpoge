module
public import Proofs.product_entropy_bounds
public import Proofs.conditional_prob_error_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real finitely_supported_weighted_measure.pushforward_entropy_formulas finitely_supported_weighted_measure.conditional_probability_and_error_bounds
open scoped Classical

private theorem product_measure_preserves_property {Ω₁ Ω₂ : Type} {μ₁ : finitely_supported_weighted_measure Ω₁} {μ₂ : finitely_supported_weighted_measure Ω₂} (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) :
    (μ₁.finset_prod_x μ₂).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  simp only [finitely_supported_weighted_measure.finset_prod_x]
  rw [Finset.sum_product, ← h₁.2]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.mul_sum, h₂.2, mul_one]

private theorem product_measure_sum_factors {Ω₁ Ω₂ : Type} (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.finset_prod_x μ₂).supp, (μ₁.finset_prod_x μ₂).w ω * (f ω.1 * g ω.2) =
      (∑ a ∈ μ₁.supp, μ₁.w a * f a) * (∑ b ∈ μ₂.supp, μ₂.w b * g b) := by
  simp only [finitely_supported_weighted_measure.finset_prod_x]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem log_one_minus_x_le_two_x {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hl
  have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

private theorem log_one_minus_t_lower_bound {t : ℝ} (h : t < 1) : t ≤ -Real.log (1 - t) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
  linarith

private theorem exp_neg_t_le_inv_t {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le ht (by linarith [Real.add_one_le_exp t])

private def weight_function_entropy_axioms_and_sumset_bounds {G : Type} [AddCommGroup G] (δ u v : ℝ) (m₁ m₂ : G) (c₁ c₂ : G → ℝ) (s g : G) : ℝ :=
  if ¬ u ≤ δ then c₂ (s - g)
  else if ¬ v ≤ δ then c₁ g
  else if s = m₁ + m₂ then (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
  else if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem weight_nonneg_entropy_axioms_and_sumset_bounds (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (boolean_component_weight : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hc₂ : ∀ g, 0 ≤ c₂ g) (s g : G) : 0 ≤ weight_function_entropy_axioms_and_sumset_bounds δ u v m₁ m₂ c₁ c₂ s g := by
  unfold weight_function_entropy_axioms_and_sumset_bounds
  split_ifs <;> first | exact hc₁ _ | exact hc₂ _ | exact div_nonneg (hc₁ _) (by norm_num) | linarith | exact mul_nonneg (by linarith) (hc₁ _)

private theorem weight_sum_le_one (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (boolean_component_weight : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hs₁ : ∀ T : Finset G, ∑ g ∈ T, c₁ g ≤ 1) (hs₂ : ∀ T : Finset G, ∑ g ∈ T, c₂ g ≤ 1)
    (s : G) (T : Finset G) : ∑ g ∈ T, weight_function_entropy_axioms_and_sumset_bounds δ u v m₁ m₂ c₁ c₂ s g ≤ 1 := by
  unfold weight_function_entropy_axioms_and_sumset_bounds
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true]
    rw [← Finset.sum_image (f := c₂) (s := T) (g := fun g => s - g) (fun a _ b _ h => sub_right_injective h)]
    exact hs₂ _
  simp only [hu', not_true_eq_false, ite_false]
  by_cases hv' : v ≤ δ
  swap
  · simp only [hv', not_false_eq_true, ite_true]
    exact hs₁ T
  simp only [hv', not_true_eq_false, ite_false]
  have h1 := hs₁ T
  have hsum : ∑ g ∈ T, c₁ g * (u + v) ≤ u + v := by
    rw [← Finset.sum_mul]; nlinarith
  split_ifs with hs
  · calc ∑ g ∈ T, (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
        ≤ ∑ g ∈ T, ((if g = m₁ then 1 - (u + v) else 0) + c₁ g * (u + v)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · nlinarith [hc₁ g]
          · linarith [mul_comm (u + v) (c₁ g)]
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          split_ifs <;> linarith
  · calc ∑ g ∈ T, (if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3)
        ≤ ∑ g ∈ T, ((if g = s - m₂ then 1 / 3 else 0) + (if g = m₁ then 1 / 3 else 0) + c₁ g / 3) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have := hc₁ g
          split_ifs <;> linarith
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            ← Finset.sum_div]
          split_ifs <;> linarith

private theorem weight_positive_entropy_axioms_and_sumset_bounds (hδ : δ ≤ 1 / 4) (boolean_component_weight : 0 ≤ v) {g y : G} (hg : 0 < c₁ g) (hy : 0 < c₂ y)
    (hgu : g ≠ m₁ → c₁ g ≤ u) : 0 < weight_function_entropy_axioms_and_sumset_bounds δ u v m₁ m₂ c₁ c₂ (g + y) g := by
  unfold weight_function_entropy_axioms_and_sumset_bounds
  split_ifs with h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  all_goals first
    | (rw [add_sub_cancel_left]; exact hy)
    | exact hg
    | linarith
    | exact mul_pos (by linarith [hgu ‹¬g = m₁›]) hg

end Kernel

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem neg_log_weight_bound (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (boolean_component_weight : 0 ≤ v) {g y : G}
    (hg : 0 < c₁ g) (hg1 : c₁ g ≤ 1) (hy : 0 < c₂ y) (hy1 : c₂ y ≤ 1) (hgu : g ≠ m₁ → c₁ g ≤ u) :
    -Real.log (weight_function_entropy_axioms_and_sumset_bounds δ u v m₁ m₂ c₁ c₂ (g + y) g) ≤
      (if u ≤ δ then 0 else 1) * -Real.log (c₂ y) + -Real.log (c₁ g) * (if v ≤ δ then 0 else 1) +
      ((if u ≤ δ then 2 * u else 0) + Real.log 3 * (if u ≤ δ ∧ g ≠ m₁ then 1 else 0)) * 1 +
      1 * ((if v ≤ δ then 2 * v else 0) + Real.log 3 * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0)) +
      2 * -Real.log (c₁ g) * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0) := by
  have l1 : 0 ≤ -Real.log (c₁ g) := by have := Real.log_nonpos hg.le hg1; linarith
  have q_times_H1_times_exp_le_H1_pi : 0 ≤ -Real.log (c₂ y) := by have := Real.log_nonpos hy.le hy1; linarith
  have H1_pi_plus_terms_le_exp_T : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h_log_neg_inv : -Real.log (1 / 3) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  unfold weight_function_entropy_axioms_and_sumset_bounds
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true, ite_false, add_sub_cancel_left, false_and]
    split_ifs <;> nlinarith
  by_cases hv' : v ≤ δ
  swap
  · simp only [hu', hv', not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and]
    split_ifs <;> nlinarith
  simp only [hu', hv', not_true_eq_false, ite_true, ite_false, true_and]
  by_cases hs : g + y = m₁ + m₂
  · simp only [hs, ite_true]
    by_cases hgm : g = m₁
    · have integrality_result : y = m₂ := by rw [hgm] at hs; exact add_left_cancel hs
      simp only [hgm, integrality_result, ite_true, ne_eq, not_true_eq_false, ite_false]
      have := log_one_minus_x_le_two_x              (add_nonneg hu boolean_component_weight) (by linarith)
      nlinarith
    · have integrality_result : y ≠ m₂ := fun h => hgm (add_right_cancel (h ▸ hs))
      simp only [hgm, integrality_result, ite_false, ne_eq, not_false_eq_true, ite_true]
      have hcu := hgu hgm
      have hτ : 0 < u + v := by linarith
      rw [Real.log_mul hτ.ne' hg.ne']
      have := Real.log_le_log hg (show c₁ g ≤ u + v by linarith)
      nlinarith
  · simp only [hs, ite_false]
    by_cases h5 : g = g + y - m₂
    · have integrality_result : y = m₂ := by
        have h' : y - m₂ = 0 := by
          calc y - m₂ = (g + y - m₂) - g := by abel
            _ = 0 := by rw [← h5, sub_self]
        exact sub_eq_zero.mp h'
      have hgm : g ≠ m₁ := fun h => hs (by rw [h, integrality_result])
      simp only [← h5, ite_true, hgm, ne_eq, not_false_eq_true]
      rw [h_log_neg_inv]
      split_ifs
      nlinarith
    · have integrality_result : y ≠ m₂ := fun h => h5 (by rw [h]; abel)
      simp only [h5, integrality_result, ite_false, ne_eq, not_false_eq_true, ite_true]
      by_cases hgm : g = m₁
      · simp only [hgm, ite_true, not_true_eq_false, ite_false]
        rw [h_log_neg_inv]
        rw [hgm] at l1
        nlinarith
      · simp only [hgm, ite_false, not_false_eq_true, ite_true]
        rw [Real.log_div hg.ne' (by norm_num)]
        nlinarith

end Kernel

private theorem key_inequality_entropy_axioms_and_sumset_bounds {ε L δ H₁ H₂ p₁ p₂ q₁ q₂ : ℝ} (h_nonneg_product_3 : L * ε = 7) (hL : 1 ≤ L) (h_delta_nonneg_2 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ2 : δ ^ 2 ≤ ε / 14) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hs : H₁ + H₂ < δ ^ 3)
    (hp₁ : L * p₁ ≤ H₁) (hp₂ : L * p₂ ≤ H₂) (hq₁ : δ * q₁ ≤ H₁) (hq₂ : δ * q₂ ≤ H₂) (h_aeval_nonzero_4 : 0 ≤ p₁)
    (p_nonneg : 0 ≤ p₂) :
    q₁ * H₂ + H₁ * q₂ + (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ + 2 * H₁ * p₂ ≤ ε * (H₁ + H₂) := by
  have H1_pi_plus_terms_le_exp_T : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have log_three_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set S := H₁ + H₂ with hS
  have hS0 : 0 ≤ S := by linarith
  have delta_cubed_bound : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have e1 : δ * (q₁ * H₂ + H₁ * q₂) ≤ 2 * H₁ * H₂ := by nlinarith
  have e2 : 2 * H₁ * H₂ ≤ S * δ ^ 3 / 2 := by nlinarith [sq_nonneg (H₁ - H₂)]
  have eval_rename_sum_inr_eq_aeval_map : q₁ * H₂ + H₁ * q₂ ≤ S * δ ^ 2 / 2 := by
    refine le_of_mul_le_mul_left ?_ h_delta_nonneg_2
    nlinarith
  have bounded_rational_projection_from_linear_map : 7 * (p₁ + p₂) ≤ S * ε := by nlinarith
  have bounded_height_and_index_main_implication : p₂ ≤ H₂ := by nlinarith
  have nonzero_weight_existence_main_implication_chains_2 : 2 * H₁ * p₂ ≤ S * δ ^ 2 / 2 := by nlinarith
  have h_weight_3 : (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ ≤ 4 * (p₁ + p₂) := by nlinarith
  nlinarith

private theorem probability_of_event {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (E : Ω → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then 1 else 0) = μ.measure_of_event E := by
  rw [finitely_supported_weighted_measure.measure_of_event, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp


private theorem product_measure_expansion {Ω₁ Ω₂ : Type} {μ₁ : finitely_supported_weighted_measure Ω₁} {μ₂ : finitely_supported_weighted_measure Ω₂} (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals)
    (F₁ w_second A₁ : Ω₁ → ℝ) (z_second F₂ A₂ E₂ : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.finset_prod_x μ₂).supp, (μ₁.finset_prod_x μ₂).w ω *
      (F₁ ω.1 * z_second ω.2 + w_second ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * w_second ω.1 * E₂ ω.2) =
    (∑ a ∈ μ₁.supp, μ₁.w a * F₁ a) * (∑ b ∈ μ₂.supp, μ₂.w b * z_second b) +
      (∑ a ∈ μ₁.supp, μ₁.w a * w_second a) * (∑ b ∈ μ₂.supp, μ₂.w b * F₂ b) + ∑ a ∈ μ₁.supp, μ₁.w a * A₁ a +
      ∑ b ∈ μ₂.supp, μ₂.w b * A₂ b + 2 * (∑ a ∈ μ₁.supp, μ₁.w a * w_second a) * (∑ b ∈ μ₂.supp, μ₂.w b * E₂ b) := by
  have e1 := product_measure_sum_factors μ₁ μ₂ F₁ z_second
  have e2 := product_measure_sum_factors μ₁ μ₂ w_second F₂
  have eval_rename_sum_inr_eq_aeval_map := product_measure_sum_factors μ₁ μ₂ A₁ (fun _ => 1)
  have bounded_rational_projection_from_linear_map := product_measure_sum_factors μ₁ μ₂ (fun _ => 1) A₂
  have bounded_height_and_index_main_implication := product_measure_sum_factors μ₁ μ₂ w_second E₂
  simp only [mul_one, one_mul, h₁.2, h₂.2] at eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
  rw [← e1, ← e2, ← eval_rename_sum_inr_eq_aeval_map, ← bounded_rational_projection_from_linear_map, mul_assoc, ← bounded_height_and_index_main_implication, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

section Side
variable {Ω α G : Type} [Nonempty G] (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (x : Ω → G) (al : Ω → α) {L δ : ℝ}
include hμ

private theorem entropy_bound_with_exp (hδ : δ = Real.exp (-L)) :
    L * ∑ a ∈ μ.supp, μ.w a * (if error_probability μ x al (al a) ≤ δ ∧ x a ≠ map_maximizer μ x al (al a) then 1 else 0) ≤
      μ.conditional_entropy_entropy_mutual_information_fundamentals x al := by
  rw [conditional_entropy_formula_pushforward_entropy_formulas μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := conditional_prob_positive_on_support μ hμ x al ha h0
  have h_last_bound : 0 ≤ -Real.log (conditional_probability_conditional_probability_and_error_bounds μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (conditional_prob_bounded μ hμ x al _ _).2; linarith
  unfold conditional_probability_conditional_probability_and_error_bounds at hc h_last_bound
  split_ifs with hE
  · have hcu := non_maximizer_prob_leq_error μ hμ x al hE.2
    unfold conditional_probability_conditional_probability_and_error_bounds at hcu
    have nonvanishing_log_representation := Real.log_le_log hc (hcu.trans hE.1)
    rw [hδ, Real.log_exp] at nonvanishing_log_representation
    nlinarith
  · nlinarith

private theorem delta_probability_bound :
    δ * ∑ a ∈ μ.supp, μ.w a * (if error_probability μ x al (al a) ≤ δ then 0 else 1) ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals x al := by
  rw [conditional_entropy_formula_pushforward_entropy_formulas μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := conditional_prob_positive_on_support μ hμ x al ha h0
  have h_last_bound : 0 ≤ -Real.log (conditional_probability_conditional_probability_and_error_bounds μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (conditional_prob_bounded μ hμ x al _ _).2; linarith
  have preservation := conditional_prob_leq_one_minus_error μ x al ha
  unfold conditional_probability_conditional_probability_and_error_bounds at hc h_last_bound preservation
  split_ifs with hF
  · nlinarith
  · have hu1 : error_probability μ x al (al a) < 1 := by linarith
    have h1 := log_one_minus_t_lower_bound hu1
    have h2 := Real.log_le_log hc preservation
    nlinarith

private theorem log3_identity :
    ∑ a ∈ μ.supp, μ.w a * ((if error_probability μ x al (al a) ≤ δ then 2 * error_probability μ x al (al a) else 0) +
      Real.log 3 * (if error_probability μ x al (al a) ≤ δ ∧ x a ≠ map_maximizer μ x al (al a) then 1 else 0)) =
    (2 + Real.log 3) *
      ∑ a ∈ μ.supp, μ.w a * (if error_probability μ x al (al a) ≤ δ ∧ x a ≠ map_maximizer μ x al (al a) then 1 else 0) := by
  have h := error_weighted_sum_equals_measure μ hμ x al (fun a => error_probability μ x al a ≤ δ)
  rw [← probability_of_event] at h
  have h2 : ∑ a ∈ μ.supp, μ.w a * (if error_probability μ x al (al a) ≤ δ then 2 * error_probability μ x al (al a) else 0) =
      2 * ∑ a ∈ μ.supp, μ.w a * (if error_probability μ x al (al a) ≤ δ then error_probability μ x al (al a) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h2, h]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Side

private theorem product_entropy_bound_entropy_axioms_and_sumset_bounds {Ω₁ Ω₂ G α β : Type} [AddCommGroup G] {ε : ℝ} (hε0 : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1)
    (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β)
    (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (hH₁ : 0 ≤ μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al) (hH₂ : 0 ≤ μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be)
    (hs : μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be < Real.exp (-21 / ε)) :
    (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) ≤
      ε * (μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be) := by
  obtain ⟨L, hessian_def⟩ : ∃ L : ℝ, L = 7 / ε := ⟨_, rfl⟩
  obtain ⟨δ, h_det_eq_7⟩ : ∃ δ : ℝ, δ = Real.exp (-L) := ⟨_, rfl⟩
  have intertwining_data : 7 ≤ L := by rw [hessian_def, le_div_iff₀ hε0]; linarith
  have h_nonneg_product_3 : L * ε = 7 := by rw [hessian_def]; field_simp
  have h_delta_nonneg_2 : 0 < δ := h_det_eq_7 ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 / 4 := by
    have := exp_neg_t_le_inv_t (show (0 : ℝ) < L by linarith)
    have : 1 / L ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) intertwining_data
    rw [h_det_eq_7]; linarith
  have delta_cubed_bound : Real.exp (-21 / ε) = δ ^ 3 := by
    rw [h_det_eq_7, ← Real.exp_nat_mul]; congr 1; rw [hessian_def]; push_cast; ring
  have hδ2 : δ ^ 2 ≤ ε / 14 := by
    have h2 : δ ^ 2 = Real.exp (-(2 * L)) := by rw [h_det_eq_7, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]
    have := exp_neg_t_le_inv_t (show (0 : ℝ) < 2 * L by linarith)
    have : 1 / (2 * L) = ε / 14 := by rw [hessian_def]; field_simp; ring
    linarith
  have hc₁ := conditional_prob_bounded μ₁ h₁ x al
  have hc₂ := conditional_prob_bounded μ₂ h₂ y be
  have hu : ∀ a, 0 ≤ error_probability μ₁ x al a := fun a => by have := (hc₁ (map_maximizer μ₁ x al a) a).2; unfold error_probability; linarith
  have boolean_component_weight : ∀ b, 0 ≤ error_probability μ₂ y be b := fun b => by have := (hc₂ (map_maximizer μ₂ y be b) b).2; unfold error_probability; linarith
  have hw : ∀ ω ∈ (μ₁.finset_prod_x μ₂).supp, 0 < (μ₁.finset_prod_x μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hpos
    simp only [finitely_supported_weighted_measure.finset_prod_x, Finset.mem_product] at hω hpos
    refine ⟨hω.1, hω.2, lt_of_le_of_ne (h₁.1 _) fun h => ?_, lt_of_le_of_ne (h₂.1 _) fun h => ?_⟩ <;>
      rw [← h] at hpos <;> simp at hpos
  have hG := entropy_lower_bound_via_log (μ₁.finset_prod_x μ₂) (product_measure_preserves_property h₁ h₂) (fun ω => x ω.1)
    (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2))
    (fun g p => weight_function_entropy_axioms_and_sumset_bounds δ (error_probability μ₁ x al p.1) (error_probability μ₂ y be p.2.1) (map_maximizer μ₁ x al p.1) (map_maximizer μ₂ y be p.2.1)
      (fun g => conditional_probability_conditional_probability_and_error_bounds μ₁ x al g p.1) (fun h => conditional_probability_conditional_probability_and_error_bounds μ₂ y be h p.2.1) p.2.2 g)
    (fun g p => weight_nonneg_entropy_axioms_and_sumset_bounds hδ1 (hu _) (boolean_component_weight _) (fun g => (hc₁ g _).1) (fun g => (hc₂ g _).1) _ _)
    (fun p => weight_sum_le_one hδ1 (hu _) (boolean_component_weight _) (fun g => (hc₁ g _).1)
      (fun T => sum_conditional_probs_leq_one μ₁ h₁ x al T _) (fun T => sum_conditional_probs_leq_one μ₂ h₂ y be T _) _ _)
    (fun ω hω hpos => by
      obtain ⟨h1, h2, hw1, exists_lift_with_decomposition⟩ := hw ω hω hpos
      exact weight_positive_entropy_axioms_and_sumset_bounds hδ1 (boolean_component_weight _) (conditional_prob_positive_on_support μ₁ h₁ x al h1 hw1) (conditional_prob_positive_on_support μ₂ h₂ y be h2 exists_lift_with_decomposition)
        (fun kernel_nonzero => non_maximizer_prob_leq_error μ₁ h₁ x al kernel_nonzero))
  obtain ⟨w_second, hℓ₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => -Real.log (conditional_probability_conditional_probability_and_error_bounds μ₁ x al (x a) (al a)) := ⟨_, rfl⟩
  obtain ⟨z_second, hℓ₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => -Real.log (conditional_probability_conditional_probability_and_error_bounds μ₂ y be (y b) (be b)) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => if error_probability μ₁ x al (al a) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => if error_probability μ₂ y be (be b) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨E₁, h_approx_condition⟩ : ∃ f : Ω₁ → ℝ,
      f = fun a => if error_probability μ₁ x al (al a) ≤ δ ∧ x a ≠ map_maximizer μ₁ x al (al a) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨E₂, h_prob_indep_bound⟩ : ∃ f : Ω₂ → ℝ,
      f = fun b => if error_probability μ₂ y be (be b) ≤ δ ∧ y b ≠ map_maximizer μ₂ y be (be b) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a =>
      (if error_probability μ₁ x al (al a) ≤ δ then 2 * error_probability μ₁ x al (al a) else 0) + Real.log 3 * E₁ a := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b =>
      (if error_probability μ₂ y be (be b) ≤ δ then 2 * error_probability μ₂ y be (be b) else 0) + Real.log 3 * E₂ b := ⟨_, rfl⟩
  refine hG.trans ((Finset.sum_le_sum (g := fun ω : Ω₁ × Ω₂ => (μ₁.finset_prod_x μ₂).w ω *
      (F₁ ω.1 * z_second ω.2 + w_second ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * w_second ω.1 * E₂ ω.2)) fun ω hω => ?_).trans ?_)
  · rcases ((product_measure_preserves_property h₁ h₂).1 ω).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, le_refl]
    obtain ⟨h1, h2, hw1, exists_lift_with_decomposition⟩ := hw ω hω h0
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := neg_log_weight_bound hδ1 (hu _) (boolean_component_weight _) (conditional_prob_positive_on_support μ₁ h₁ x al h1 hw1) (hc₁ _ _).2
      (conditional_prob_positive_on_support μ₂ h₂ y be h2 exists_lift_with_decomposition) (hc₂ _ _).2 (fun kernel_nonzero => non_maximizer_prob_leq_error μ₁ h₁ x al kernel_nonzero)
      (δ := δ) (m₁ := map_maximizer μ₁ x al (al ω.1)) (m₂ := map_maximizer μ₂ y be (be ω.2)) (u := error_probability μ₁ x al (al ω.1))
      (v := error_probability μ₂ y be (be ω.2)) (c₁ := fun g => conditional_probability_conditional_probability_and_error_bounds μ₁ x al g (al ω.1))
      (c₂ := fun h => conditional_probability_conditional_probability_and_error_bounds μ₂ y be h (be ω.2)) (g := x ω.1) (y := y ω.2)
    subst hℓ₁ hℓ₂ hF₁ hF₂ h_approx_condition h_prob_indep_bound hA₁ hA₂
    simp only [mul_one, one_mul] at this
    exact this
  · rw [product_measure_expansion h₁ h₂]
    have hp₁ := entropy_bound_with_exp μ₁ h₁ x al h_det_eq_7
    have hp₂ := entropy_bound_with_exp μ₂ h₂ y be h_det_eq_7
    have hq₁ := delta_probability_bound (δ := δ) μ₁ h₁ x al
    have hq₂ := delta_probability_bound (δ := δ) μ₂ h₂ y be
    have log3_applied := log3_identity (δ := δ) μ₁ h₁ x al
    have h_log3_eq := log3_identity (δ := δ) μ₂ h₂ y be
    have h_entropy_symm_2 := (conditional_entropy_formula_pushforward_entropy_formulas μ₁ h₁.1 x al).symm
    have h_entropy_symm := (conditional_entropy_formula_pushforward_entropy_formulas μ₂ h₂.1 y be).symm
    have h_aeval_nonzero_4 : 0 ≤ ∑ a ∈ μ₁.supp, μ₁.w a * E₁ a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (h₁.1 a) (by rw [h_approx_condition]; dsimp only; split_ifs <;> norm_num)
    have p_nonneg : 0 ≤ ∑ b ∈ μ₂.supp, μ₂.w b * E₂ b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (h₂.1 b) (by rw [h_prob_indep_bound]; dsimp only; split_ifs <;> norm_num)
    subst hℓ₁ hℓ₂ hF₁ hF₂ h_approx_condition h_prob_indep_bound hA₁ hA₂
    unfold conditional_probability_conditional_probability_and_error_bounds at *
    rw [log3_applied, h_log3_eq, h_entropy_symm_2, h_entropy_symm]
    have key := key_inequality_entropy_axioms_and_sumset_bounds h_nonneg_product_3 (by linarith) h_delta_nonneg_2 (by linarith) hδ2 hH₁ hH₂ (delta_cubed_bound ▸ hs) hp₁ hp₂ hq₁ hq₂
      h_aeval_nonzero_4 p_nonneg
    linarith

theorem entropy_axioms_imply_product_small_sum_bound : entropy_axioms_implies_product_small_bound := by
  intro formal_etale_algebraic_uniqueness ε hε0 epsilon_minus_one_mem Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hs
  have hmono := (formal_etale_algebraic_uniqueness (μ₁.finset_prod_x μ₂) (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) W
    (product_measure_preserves_property h₁ h₂)).2.2.2.1 hW
  exact hmono.trans
    (product_entropy_bound_entropy_axioms_and_sumset_bounds hε0 epsilon_minus_one_mem μ₁ μ₂ x al y be h₁ h₂ (formal_etale_algebraic_uniqueness μ₁ x al al h₁).1 (formal_etale_algebraic_uniqueness μ₂ y be be h₂).1 hs)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
