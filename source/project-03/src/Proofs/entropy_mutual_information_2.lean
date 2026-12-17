module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real
open scoped Classical

namespace finitely_supported_weighted_measure
variable {Ω α β γ : Type}

private def conditional_probability_entropy_mutual_information_fundamentals (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (ω : Ω) : ℝ := μ.measure_of_event fun ω' => X ω' = X ω

private lemma conditional_probability_sum_formula (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (ω : Ω) :
    conditional_probability_entropy_mutual_information_fundamentals μ X ω = ∑ a ∈ μ.supp, if X a = X ω then μ.w a else 0 := by
  unfold conditional_probability_entropy_mutual_information_fundamentals measure_of_event
  rw [Finset.sum_filter]

private lemma entropy_formula_pushforward_entropy_formulas (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) :
    μ.entropy_of_map X = ∑ ω ∈ μ.supp, -(μ.w ω * log (conditional_probability_entropy_mutual_information_fundamentals μ X ω)) := by
  unfold conditional_probability_entropy_mutual_information_fundamentals
  rw [← Finset.sum_fiberwise_of_maps_to (t := μ.supp.image X) (g := X)
    (fun ω hω => Finset.mem_image_of_mem X hω)]
  unfold entropy_of_map
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      -(μ.w ω * log (μ.measure_of_event fun ω' => X ω' = X ω)) =
        -(μ.w ω * log (μ.measure_of_event fun ω' => X ω' = x)) := by
    intro ω hω
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, negMulLog, measure_of_event, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring

private lemma pointwise_mass_leq_conditional_prob (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) {ω : Ω} (hω : ω ∈ μ.supp) :
    μ.w ω ≤ conditional_probability_entropy_mutual_information_fundamentals μ X ω :=
  Finset.single_le_sum (f := μ.w) (fun ω' _ => hμ.1 ω') (Finset.mem_filter.2 ⟨hω, rfl⟩)

private lemma measure_nonneg_entropy_measure_bound (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma conditional_prob_monotone_under_refinement (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {X : Ω → α} {Y : Ω → β}
    (h : μ.y_determines_x Y X) {ω : Ω} (hω : ω ∈ μ.supp) : conditional_probability_entropy_mutual_information_fundamentals μ Y ω ≤ conditional_probability_entropy_mutual_information_fundamentals μ X ω := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' h_omega_ge_half => ?_) fun ω' _ _ => hμ.1 ω'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h_omega_ge_half
  exact Finset.mem_filter.2 ⟨h1, h ω' h1 ω hω h2⟩

private lemma entropy_level_set_invariance (μ : finitely_supported_weighted_measure Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.entropy_of_map X = μ.entropy_of_map Y := by
  rw [entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [conditional_probability_entropy_mutual_information_fundamentals, measure_of_event]
  rw [Finset.filter_congr fun ω' h_omega_ge_half => h ω hω ω' h_omega_ge_half]

private lemma marginal_sums_to_one (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) :
    ∑ x ∈ μ.supp.image X, μ.measure_of_event (fun ω => X ω = x) = 1 := by
  unfold measure_of_event
  rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem X hω), hμ.2]

private lemma entropy_leq_log_cardinality (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) :
    μ.entropy_of_map X ≤ log #(μ.supp.image X) := by
  set t := μ.supp.image X
  have kernel_nonzero : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hμ.2
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hn : (0 : ℝ) < #t := by exact_mod_cast (kernel_nonzero.image X).card_pos
  have hj := concaveOn_negMulLog.le_map_sum (t := t) (w := fun _ => 1 / (#t : ℝ))
    (p := fun x => μ.measure_of_event fun ω => X ω = x) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun x _ => Set.mem_Ici.2 (measure_nonneg_entropy_measure_bound μ hμ _))
  have hs : ∑ x ∈ t, μ.measure_of_event (fun ω => X ω = x) = 1 := marginal_sums_to_one μ hμ X
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hs, mul_one] at hj
  have hl : negMulLog (1 / (#t : ℝ)) = log #t / #t := by
    rw [negMulLog, one_div, log_inv]; ring
  rw [hl] at hj
  unfold entropy_of_map
  have := mul_le_mul_of_nonneg_left hj hn.le
  rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul, mul_div_cancel₀ _ hn.ne'] at this

private lemma mutual_information_nonneg (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β) :
    0 ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y := by
  rw [conditional_entropy_entropy_mutual_information_fundamentals, entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun ω hω => ?_
  rcases (hμ.1 ω).eq_or_lt with h | h
  · rw [← h]; simp
  have h1 := h.trans_le (pointwise_mass_leq_conditional_prob μ hμ (fun ω => (X ω, Y ω)) hω)
  have h2 : conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Y ω)) ω ≤ conditional_probability_entropy_mutual_information_fundamentals μ Y ω :=
    conditional_prob_monotone_under_refinement μ hμ (fun _ _ _ _ e => congrArg Prod.snd e) hω
  have := mul_le_mul_of_nonneg_left (log_le_log h1 h2) h.le
  linarith

private lemma conditional_mass_ratio_sum_leq_one (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (x : α) :
    ∑ ω ∈ μ.supp with X ω = x, μ.w ω / conditional_probability_entropy_mutual_information_fundamentals μ X ω ≤ 1 := by
  have : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x), μ.w ω / conditional_probability_entropy_mutual_information_fundamentals μ X ω =
      μ.w ω / μ.measure_of_event fun ω' => X ω' = x := by
    intro ω hω
    unfold conditional_probability_entropy_mutual_information_fundamentals
    rw [(Finset.mem_filter.1 hω).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  exact div_self_le_one (μ.measure_of_event fun ω' => X ω' = x)

private lemma data_processing_inequality_entropy_mutual_information_fundamentals (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (morphism_evaluation_at_points : μ.y_determines_x Z Y) :
    ∑ ω ∈ μ.supp, μ.w ω * (conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Y ω)) ω * conditional_probability_entropy_mutual_information_fundamentals μ Z ω /
      (conditional_probability_entropy_mutual_information_fundamentals μ Y ω * conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω)) ≤ 1 := by
  have exp_nilpotent_intertiner : ∀ ω ∈ μ.supp, μ.w ω * (conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Y ω)) ω * conditional_probability_entropy_mutual_information_fundamentals μ Z ω /
      (conditional_probability_entropy_mutual_information_fundamentals μ Y ω * conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω)) =
      ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, if Y b = Y a then μ.w a / conditional_probability_entropy_mutual_information_fundamentals μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω else 0) else 0 := by
    intro ω hω
    rw [conditional_probability_sum_formula μ (fun ω => (X ω, Y ω)) ω, conditional_probability_sum_formula μ Z ω, Finset.sum_mul_sum,
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hc : X a = X ω ∧ Y a = Y ω ∧ Z b = Z ω
    · obtain ⟨hx, hy, hz⟩ := hc
      have hyb : Y b = Y a := (morphism_evaluation_at_points b hb ω hω hz).trans hy.symm
      have hp : conditional_probability_entropy_mutual_information_fundamentals μ Y ω = conditional_probability_entropy_mutual_information_fundamentals μ Y a := by unfold conditional_probability_entropy_mutual_information_fundamentals; rw [hy]
      rw [ite_eq_left (Prod.ext hx hy), ite_eq_left hz, ite_eq_left hyb, ite_eq_left (Prod.ext hx.symm hz.symm), hp]
      ring
    · have hL : ∀ c : ℝ, c = 0 → μ.w ω * (c / (conditional_probability_entropy_mutual_information_fundamentals μ Y ω * conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω)) = 0 :=
        fun c hc0 => by rw [hc0, zero_div, mul_zero]
      rw [hL _ (by
        by_cases h1 : (X a, Y a) = (X ω, Y ω)
        · have h2 : ¬ Z b = Z ω := fun h2 => hc ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, h2⟩
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul])]
      by_cases hyb : Y b = Y a
      · rw [ite_eq_left hyb, ite_eq_right (fun e => hc ⟨(congrArg Prod.fst e).symm,
          ((morphism_evaluation_at_points ω hω b hb (congrArg Prod.snd e)).trans hyb).symm, (congrArg Prod.snd e).symm⟩), mul_zero]
      · rw [ite_eq_right hyb]
  rw [Finset.sum_congr rfl exp_nilpotent_intertiner, Finset.sum_comm]
  calc ∑ a ∈ μ.supp, ∑ ω ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / conditional_probability_entropy_mutual_information_fundamentals μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω else 0) else 0)
      = ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, ∑ ω ∈ μ.supp, (if Y b = Y a then μ.w a / conditional_probability_entropy_mutual_information_fundamentals μ Y a * μ.w b *
        (if (X ω, Z ω) = (X a, Z b) then μ.w ω / conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a ∈ μ.supp, ∑ b ∈ μ.supp, (if Y b = Y a then μ.w a / conditional_probability_entropy_mutual_information_fundamentals μ Y a * μ.w b else 0) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hyb : Y b = Y a
        · simp only [ite_eq_left hyb]
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          have hc : 0 ≤ μ.w a / conditional_probability_entropy_mutual_information_fundamentals μ Y a * μ.w b :=
            mul_nonneg (div_nonneg (hμ.1 a) (measure_nonneg_entropy_measure_bound μ hμ _)) (hμ.1 b)
          have h2 := mul_le_mul_of_nonneg_left
            (conditional_mass_ratio_sum_leq_one μ (fun ω => (X ω, Z ω)) (X a, Z b)) hc
          rw [mul_one] at h2
          convert h2
        · simp only [ite_eq_right hyb, Finset.sum_const_zero, le_refl]
    _ ≤ ∑ a ∈ μ.supp, μ.w a := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        change μ.w a / conditional_probability_entropy_mutual_information_fundamentals μ Y a * conditional_probability_entropy_mutual_information_fundamentals μ Y a ≤ μ.w a
        by_cases hp0 : conditional_probability_entropy_mutual_information_fundamentals μ Y a = 0
        · rw [hp0, mul_zero]; exact hμ.1 a
        · rw [div_mul_cancel₀ _ hp0]
    _ = 1 := hμ.2

private lemma conditional_expectation_monotonicity (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (morphism_evaluation_at_points : μ.y_determines_x Z Y) : μ.conditional_entropy_entropy_mutual_information_fundamentals X Z ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y := by
  have hT := data_processing_inequality_entropy_mutual_information_fundamentals μ hμ X Y Z morphism_evaluation_at_points
  have key : ∀ ω ∈ μ.supp, μ.w ω * (1 - conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Y ω)) ω * conditional_probability_entropy_mutual_information_fundamentals μ Z ω /
      (conditional_probability_entropy_mutual_information_fundamentals μ Y ω * conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω)) ≤
      μ.w ω * (log (conditional_probability_entropy_mutual_information_fundamentals μ Y ω) + log (conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω) -
        log (conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Y ω)) ω) - log (conditional_probability_entropy_mutual_information_fundamentals μ Z ω)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    have p1 := h.trans_le (pointwise_mass_leq_conditional_prob μ hμ (fun ω => (X ω, Y ω)) hω)
    have p2 := h.trans_le (pointwise_mass_leq_conditional_prob μ hμ Z hω)
    have two_pow_le_ack_three := h.trans_le (pointwise_mass_leq_conditional_prob μ hμ Y hω)
    have pow_four_le_two_pow := h.trans_le (pointwise_mass_leq_conditional_prob μ hμ (fun ω => (X ω, Z ω)) hω)
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have hu := one_sub_inv_le_log_of_pos (x := conditional_probability_entropy_mutual_information_fundamentals μ Y ω * conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Z ω)) ω /
      (conditional_probability_entropy_mutual_information_fundamentals μ (fun ω => (X ω, Y ω)) ω * conditional_probability_entropy_mutual_information_fundamentals μ Z ω)) (by positivity)
    rw [log_div (by positivity) (by positivity), log_mul two_pow_le_ack_three.ne' pow_four_le_two_pow.ne', log_mul p1.ne' p2.ne', inv_div] at hu
    linarith
  rw [conditional_entropy_entropy_mutual_information_fundamentals, conditional_entropy_entropy_mutual_information_fundamentals, entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas, entropy_formula_pushforward_entropy_formulas]
  have hs := Finset.sum_le_sum key
  simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  simp only [Finset.sum_neg_distrib]
  rw [hμ.2] at hs
  linarith

end finitely_supported_weighted_measure

open finitely_supported_weighted_measure in
theorem main_entropy_theorem : entropy_axioms := by
  intro Ω α β γ μ X Y Z hμ
  have hXY : μ.conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ μ.entropy_of_map X := by
    have h := conditional_expectation_monotonicity μ hμ X (fun _ => ()) Y (fun _ _ _ _ _ => rfl)
    have e1 : μ.entropy_of_map (fun ω => (X ω, ())) = μ.entropy_of_map X :=
      entropy_level_set_invariance μ fun ω _ ω' _ => by simp
    have e2 : μ.entropy_of_map (fun _ : Ω => ()) = 0 := by
      rw [entropy_formula_pushforward_entropy_formulas]
      refine Finset.sum_eq_zero fun ω _ => ?_
      have : conditional_probability_entropy_mutual_information_fundamentals μ (fun _ : Ω => ()) ω = 1 := by
        unfold conditional_probability_entropy_mutual_information_fundamentals measure_of_event
        simp [hμ.2]
      rw [this, log_one, mul_zero, neg_zero]
    simp only [conditional_entropy_entropy_mutual_information_fundamentals] at h ⊢
    rwa [e1, e2, sub_zero] at h
  refine ⟨mutual_information_nonneg μ hμ X Y, hXY, entropy_leq_log_cardinality μ hμ X, conditional_expectation_monotonicity μ hμ X Y Z, ?_, ?_⟩
  · intro h
    rw [conditional_entropy_entropy_mutual_information_fundamentals, sub_eq_zero]
    refine entropy_level_set_invariance μ fun ω hω ω' h_omega_ge_half => ⟨fun e => congrArg Prod.snd e, fun e => ?_⟩
    exact Prod.ext (h ω' h_omega_ge_half ω hω e) e
  · have e1 : μ.entropy_of_map (fun ω => ((X ω, Z ω), Y ω)) = μ.entropy_of_map (fun ω => (X ω, (Y ω, Z ω))) :=
      entropy_level_set_invariance μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    have e2 : μ.entropy_of_map (fun ω => (Z ω, Y ω)) = μ.entropy_of_map (fun ω => (Y ω, Z ω)) :=
      entropy_level_set_invariance μ fun ω _ ω' _ => by simp only [Prod.mk.injEq]; tauto
    simp only [conditional_entropy_entropy_mutual_information_fundamentals, e1, e2]
    ring

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
