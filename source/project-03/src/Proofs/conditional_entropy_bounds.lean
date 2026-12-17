module
public import Proofs.entropy_sumset_balance

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.conditional_entropy_decomposition
open Finset Real entropy_sumset_definitions
open scoped Classical

variable {Ω β : Type}

theorem measure_split_by_event_conditional_entropy_decomposition (μ : finitely_supported_weighted_measure Ω) (E F : Ω → Prop) :
    μ.measure_of_event (fun ω => E ω ∧ F ω) + μ.measure_of_event (fun ω => ¬ E ω ∧ F ω) = μ.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter F) E, Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext ω <;> simp [and_comm]

theorem neg_mul_log_pair_sum_decomposition (μ : finitely_supported_weighted_measure Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.entropy_of_map (fun ω => (B ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLog (μ.measure_of_event fun ω => B ω ∧ Y ω = y) + negMulLog (μ.measure_of_event fun ω => ¬ B ω ∧ Y ω = y)) := by
  unfold finitely_supported_weighted_measure.entropy_of_map
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product, Fintype.sum_Prop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2 <;> (unfold finitely_supported_weighted_measure.measure_of_event; congr 1; ext ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have : (μ.measure_of_event fun ω => (B ω, Y ω) = p) = 0 := by
      unfold finitely_supported_weighted_measure.measure_of_event
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hω.2]
      convert Finset.mem_image_of_mem (fun ω => (B ω, Y ω)) hω.1
    rw [this, negMulLog_zero]

theorem neg_mul_log_to_bin_entropy (a m : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) - negMulLog m = m * binEntropy (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    subst this; rw [← hm]; simp
  · have h1 : m * (a / m) = a := by field_simp
    have key : ∀ p : ℝ, negMulLog (m * p) + negMulLog (m - m * p) - negMulLog m =
        m * (negMulLog p + negMulLog (1 - p)) := by
      intro p
      rw [show m - m * p = m * (1 - p) by ring, negMulLog_mul, negMulLog_mul]
      ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← key, h1]

theorem conditional_entropy_decomposition_2 (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (B : Ω → Prop) (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals B Y = ∑ y ∈ μ.supp.image Y, (μ.measure_of_event fun ω => Y ω = y) *
      binEntropy ((μ.measure_of_event fun ω => B ω ∧ Y ω = y) / μ.measure_of_event fun ω => Y ω = y) := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  rw [neg_mul_log_pair_sum_decomposition]
  unfold finitely_supported_weighted_measure.entropy_of_map
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := measure_split_by_event_conditional_entropy_decomposition μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.measure_of_event fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.measure_of_event fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← neg_mul_log_to_bin_entropy _ _ ha (by linarith)]
  have : (μ.measure_of_event fun ω => ¬ B ω ∧ Y ω = y) = (μ.measure_of_event fun ω => Y ω = y) - μ.measure_of_event fun ω => B ω ∧ Y ω = y := by
    linarith
  rw [this]

theorem measure_partition_by_map (μ : finitely_supported_weighted_measure Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.measure_of_event (fun ω => E ω ∧ Y ω = y) = μ.measure_of_event E := by
  unfold finitely_supported_weighted_measure.measure_of_event
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.filter_filter]

theorem neg_mul_log_identity (p : ℝ) : entropy_like_function p = p + negMulLog p := by
  simp only [entropy_like_function, negMulLog]; ring

theorem lower_bound_on_unit_interval {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ entropy_like_function p := by
  rw [neg_mul_log_identity]; linarith [negMulLog_nonneg h0 h1]

theorem upper_bound_by_one {p : ℝ} (h0 : 0 ≤ p) : entropy_like_function p ≤ 1 := by
  rw [neg_mul_log_identity]; linarith [negMulLog_le_one_sub_self h0]

theorem concave_on_nonneg_reals : ConcaveOn ℝ (Set.Ici 0) entropy_like_function := by
  have : entropy_like_function = fun p => id p + negMulLog p := funext neg_mul_log_identity
  rw [this]
  exact (concaveOn_id (convex_Ici 0)).add concaveOn_negMulLog

theorem monotone_on_unit_interval {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    entropy_like_function x ≤ entropy_like_function y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · exact (upper_bound_by_one hx).trans (by simp [entropy_like_function])
  · have hx1 : x < 1 := hxy.trans_lt hy1
    set t := (1 - y) / (1 - x) with ht
    have height_of_finite_family_nonneg : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have height_eq_one_when_in_ring : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have kernel_nonzero : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have derivation_comb_zero : t * x + (1 - t) * 1 = y := by
      rw [ht]; field_simp; ring
    have := concave_on_nonneg_reals.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) height_of_finite_family_nonneg height_eq_one_when_in_ring
      (by ring)
    simp only [smul_eq_mul] at this
    rw [derivation_comb_zero] at this
    have h1 : entropy_like_function 1 = 1 := by simp [entropy_like_function]
    rw [h1] at this
    have := upper_bound_by_one hx
    nlinarith

theorem bin_entropy_le {p : ℝ} (h1 : p ≤ 1) : binEntropy p ≤ entropy_like_function p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, neg_mul_log_identity]
  linarith [negMulLog_le_one_sub_self (x := 1 - p) (by linarith)]

theorem bin_entropy_le_of_2p1mp {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ entropy_like_function (2 * p * (1 - p)) := by
  have integral_valued_implies_bounded_denominator : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total p (1 / 2) with hp | hp
  · exact (bin_entropy_le h1).trans
      (monotone_on_unit_interval h0 (by nlinarith) integral_valued_implies_bounded_denominator)
  · rw [← binEntropy_one_sub]
    exact (bin_entropy_le (by linarith)).trans
      (monotone_on_unit_interval (by linarith) (by nlinarith) integral_valued_implies_bounded_denominator)

theorem half_le_bin_entropy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    entropy_like_function p / 2 ≤ binEntropy p := by
  rcases eq_or_lt_of_le h0 with rfl | hp
  · simp [entropy_like_function]
  have l_ne_one : Real.log (1 - p) ≤ -p := by linarith [Real.log_le_sub_one_of_pos (x := 1 - p) (by linarith)]
  have linear_le_tower : Real.log p ≤ 0 := Real.log_nonpos h0 (by linarith)
  have h3 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * -p := mul_le_mul_of_nonneg_left l_ne_one (by linarith)
  have h4 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 linear_le_tower
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [entropy_like_function, negMulLog]
  nlinarith

theorem conditional_entropy_sum_bound (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (B : Ω → Prop) (Y : Ω → β)
    (h_norm_inequality : ∀ y, 2 * μ.measure_of_event (fun ω => B ω ∧ Y ω = y) ≤ μ.measure_of_event fun ω => Y ω = y) :
    (∑ y ∈ μ.supp.image Y, (μ.measure_of_event fun ω => Y ω = y) *
      entropy_like_function ((μ.measure_of_event fun ω => B ω ∧ Y ω = y) / μ.measure_of_event fun ω => Y ω = y)) / 2 ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals B Y := by
  rw [conditional_entropy_decomposition_2 μ hμ, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : 0 ≤ μ.measure_of_event fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha : 0 ≤ μ.measure_of_event fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hq : (μ.measure_of_event fun ω => B ω ∧ Y ω = y) / (μ.measure_of_event fun ω => Y ω = y) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_iff₀ h]; linarith [h_norm_inequality y]
  have := half_le_bin_entropy (div_nonneg ha hm) hq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left this hm

theorem measure_B_le_twice_conditional_entropy (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (B : Ω → Prop) (Y : Ω → β)
    (h_norm_inequality : ∀ y, 2 * μ.measure_of_event (fun ω => B ω ∧ Y ω = y) ≤ μ.measure_of_event fun ω => Y ω = y) :
    μ.measure_of_event B ≤ 2 * μ.conditional_entropy_entropy_mutual_information_fundamentals B Y := by
  have h := conditional_entropy_sum_bound μ hμ B Y h_norm_inequality
  rw [← measure_partition_by_map μ B Y]
  have : ∑ y ∈ μ.supp.image Y, μ.measure_of_event (fun ω => B ω ∧ Y ω = y) ≤
      ∑ y ∈ μ.supp.image Y, (μ.measure_of_event fun ω => Y ω = y) *
        entropy_like_function ((μ.measure_of_event fun ω => B ω ∧ Y ω = y) / μ.measure_of_event fun ω => Y ω = y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hm : 0 ≤ μ.measure_of_event fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have ha : 0 ≤ μ.measure_of_event fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hb : 0 ≤ μ.measure_of_event fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hs := measure_split_by_event_conditional_entropy_decomposition μ B (fun ω => Y ω = y)
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : (μ.measure_of_event fun ω => B ω ∧ Y ω = y) = 0 := by linarith
      rw [this, ← h0]; simp
    · have hq : (μ.measure_of_event fun ω => B ω ∧ Y ω = y) / (μ.measure_of_event fun ω => Y ω = y) ≤ 1 := by
        rw [div_le_one h0]; linarith
      have := mul_le_mul_of_nonneg_left (lower_bound_on_unit_interval (div_nonneg ha hm) hq) hm
      rwa [mul_div_cancel₀ _ h0.ne'] at this
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.conditional_entropy_decomposition
