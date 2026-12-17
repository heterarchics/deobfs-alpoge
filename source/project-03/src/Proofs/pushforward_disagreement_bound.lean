module
public import Proofs.conditional_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.pushforward_disagreement
open Finset Real entropy_sumset_definitions conditional_entropy_decomposition
open scoped Classical

variable {Ω γ : Type}

theorem average_of_filtered_count_ratio (μ : finitely_supported_weighted_measure Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.indicator_embed W).measure_of_event E = ∑ y ∈ μ.supp.image W,
      (∑ p ∈ (μ.supp ×ˢ μ.supp).filter (fun p => (W p.1 = y ∧ W p.2 = y) ∧ E p), μ.w p.1 * μ.w p.2) /
        μ.measure_of_event (fun ω => W ω = y) := by
  show ∑ p ∈ ((μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2).filter E,
    μ.w p.1 * μ.w p.2 / (μ.measure_of_event fun ω => W ω = W p.1) = _
  rw [Finset.filter_filter, ← Finset.sum_fiberwise_of_maps_to (g := fun p => W p.1) (t := μ.supp.image W)
    (fun p hp => Finset.mem_image_of_mem W (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_div, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun p hp => ?_
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, ⟨h12, hE⟩, h1⟩
      exact ⟨hp, ⟨h1, h12.symm.trans h1⟩, hE⟩
    · rintro ⟨hp, ⟨h1, h2⟩, hE⟩
      exact ⟨hp, ⟨h1.trans h2.symm, hE⟩, h1⟩
  · rw [(Finset.mem_filter.mp hp).2.1.1]

theorem pushforward_disagreement_formula (μ : finitely_supported_weighted_measure Ω) (B : Ω → Prop) (W : Ω → γ) :
    (μ.indicator_embed W).measure_of_event (fun p => ¬ (B p.1 ↔ B p.2)) = ∑ y ∈ μ.supp.image W,
      2 * (μ.measure_of_event fun ω => B ω ∧ W ω = y) * ((μ.measure_of_event fun ω => W ω = y) - μ.measure_of_event fun ω => B ω ∧ W ω = y) /
        μ.measure_of_event (fun ω => W ω = y) := by
  rw [average_of_filtered_count_ratio]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  set A := μ.supp.filter fun ω => B ω ∧ W ω = y
  set A' := μ.supp.filter fun ω => ¬ B ω ∧ W ω = y
  have hdis : Disjoint (A ×ˢ A') (A' ×ˢ A) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [A, A', Finset.mem_filter, Finset.mem_product] at h1 h2
    exact h2.1.2.1 h1.1.2.1
  have hsplit := measure_split_by_event_conditional_entropy_decomposition μ B (fun ω => W ω = y)
  have ha : (∑ ω ∈ A, μ.w ω) = μ.measure_of_event fun ω => B ω ∧ W ω = y := by simp [A, finitely_supported_weighted_measure.measure_of_event]
  have ha' : (∑ ω ∈ A', μ.w ω) = μ.measure_of_event fun ω => ¬ B ω ∧ W ω = y := by simp [A', finitely_supported_weighted_measure.measure_of_event]
  refine (Finset.sum_congr (s₂ := A ×ˢ A' ∪ A' ×ˢ A) ?_ (fun _ _ => rfl)).trans ?_
  · ext p
    simp only [A, A', Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  rw [Finset.sum_union hdis, Finset.sum_product, Finset.sum_product, ← Finset.sum_mul_sum,
    ← Finset.sum_mul_sum, ha, ha']
  rw [show (μ.measure_of_event fun ω => W ω = y) - (μ.measure_of_event fun ω => B ω ∧ W ω = y) = μ.measure_of_event fun ω => ¬ B ω ∧ W ω = y by
    linarith]
  ring

theorem disagreement_bound_pushforward_disagreement (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (B : Ω → Prop) (W : Ω → γ) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals B W ≤ entropy_like_function ((μ.indicator_embed W).measure_of_event (fun p => ¬ (B p.1 ↔ B p.2))) := by
  rw [conditional_entropy_decomposition_2 μ hμ, pushforward_disagreement_formula μ]
  set m : γ → ℝ := fun y => μ.measure_of_event fun ω => W ω = y with m_def
  set a : γ → ℝ := fun y => μ.measure_of_event fun ω => B ω ∧ W ω = y with a_norm_sq
  have hm0 : ∀ y, 0 ≤ m y := fun y => Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha0 : ∀ y, 0 ≤ a y := fun y => Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ham : ∀ y, a y ≤ m y := fun y => by
    have := measure_split_by_event_conditional_entropy_decomposition μ B (fun ω => W ω = y)
    have : 0 ≤ μ.measure_of_event fun ω => ¬ B ω ∧ W ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    simp only [a_norm_sq, m_def]; linarith
  have zero_character_bounded_denominator : ∀ y, 0 ≤ a y / m y := fun y => div_nonneg (ha0 y) (hm0 y)
  have integral_valued_implies_bounded_denominator : ∀ y, a y / m y ≤ 1 := fun y => div_le_one_of_le₀ (ham y) (hm0 y)
  have hsum : ∑ y ∈ μ.supp.image W, m y = 1 := by
    rw [← hμ.2]
    have := measure_partition_by_map μ (fun _ => True) W
    simp only [true_and] at this
    rw [this]
    unfold finitely_supported_weighted_measure.measure_of_event
    simp
  calc ∑ y ∈ μ.supp.image W, m y * binEntropy (a y / m y)
      ≤ ∑ y ∈ μ.supp.image W, m y * entropy_like_function (2 * (a y / m y) * (1 - a y / m y)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (bin_entropy_le_of_2p1mp (zero_character_bounded_denominator y) (integral_valued_implies_bounded_denominator y)) (hm0 y)
    _ ≤ entropy_like_function (∑ y ∈ μ.supp.image W, m y * (2 * (a y / m y) * (1 - a y / m y))) := by
        have := concave_on_nonneg_reals.le_map_sum (t := μ.supp.image W) (w := m)
          (p := fun y => 2 * (a y / m y) * (1 - a y / m y)) (fun y _ => hm0 y) hsum
          (fun y _ => Set.mem_Ici.mpr (mul_nonneg (mul_nonneg zero_le_two (zero_character_bounded_denominator y)) (by linarith [integral_valued_implies_bounded_denominator y])))
        simpa only [smul_eq_mul] using this
    _ = entropy_like_function (∑ y ∈ μ.supp.image W, 2 * a y * (m y - a y) / m y) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases eq_or_lt_of_le (hm0 y) with h | h
        · rw [← h]; simp
        · field_simp

theorem pushforward_total_measure_one (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (W : Ω → γ) : (μ.indicator_embed W).measure_of_event (fun _ => True) = 1 := by
  rw [average_of_filtered_count_ratio, ← hμ.2]
  have hs := measure_partition_by_map μ (fun _ => True) W
  simp only [true_and] at hs
  have cubic_diophantine_bound_for_helper_fn : (μ.measure_of_event fun _ => True) = ∑ ω ∈ μ.supp, μ.w ω := by simp [finitely_supported_weighted_measure.measure_of_event]
  rw [← cubic_diophantine_bound_for_helper_fn, ← hs]
  refine Finset.sum_congr rfl fun y _ => ?_
  set S := μ.supp.filter fun ω => W ω = y
  have hm : (μ.measure_of_event fun ω => W ω = y) = ∑ ω ∈ S, μ.w ω := by simp [S, finitely_supported_weighted_measure.measure_of_event]
  have key : ∀ s : Finset (Ω × Ω), s = S ×ˢ S →
      (∑ p ∈ s, μ.w p.1 * μ.w p.2) / (μ.measure_of_event fun ω => W ω = y) = μ.measure_of_event fun ω => W ω = y := by
    intro s hs
    rw [hs, Finset.sum_product, ← Finset.sum_mul_sum, ← hm]
    rcases eq_or_lt_of_le (show 0 ≤ μ.measure_of_event fun ω => W ω = y from Finset.sum_nonneg fun ω _ => hμ.1 ω) with h | h
    · rw [← h]; simp
    · field_simp
  apply key
  ext p
  simp only [S, Finset.mem_filter, Finset.mem_product, and_true]
  tauto

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.pushforward_disagreement
