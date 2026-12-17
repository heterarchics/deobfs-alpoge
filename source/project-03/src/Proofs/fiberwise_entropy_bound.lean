module
public import Proofs.conditional_entropy_bounds
public import Proofs.entropy_decomposition_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.fiberwise_entropy_bound
open Finset Real
open scoped Classical

variable {Ω β : Type}

theorem entropy_bound_by_fiberwise_log_sum (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals B Y ≤ ∑ y ∈ μ.supp.image Y, ((μ.measure_of_event fun ω => B ω ∧ Y ω = y) * -Real.log (q y) +
      (μ.measure_of_event fun ω => ¬ B ω ∧ Y ω = y) * -Real.log (1 - q y)) := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  rw [conditional_entropy_decomposition.neg_mul_log_pair_sum_decomposition]
  unfold finitely_supported_weighted_measure.entropy_of_map
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit := conditional_entropy_decomposition.measure_split_by_event_conditional_entropy_decomposition μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.measure_of_event fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.measure_of_event fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← hsplit]
  exact entropy_decomposition_bounds.neg_mul_log_inequality_entropy_decomposition_bounds ha hb (hq y).1 (hq y).2

theorem fiber_sum_reindexing_fiberwise_entropy_bound (μ : finitely_supported_weighted_measure Ω) (E : Ω → Prop) (Y : Ω → β) (f : β → ℝ) :
    ∑ y ∈ μ.supp.image Y, (μ.measure_of_event fun ω => E ω ∧ Y ω = y) * f y = ∑ ω ∈ μ.supp with E ω, μ.w ω * f (Y ω) := by
  unfold finitely_supported_weighted_measure.measure_of_event
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter] at hω
  rw [hω.2.2]

theorem entropy_bound_by_pointwise_log (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals B Y ≤ μ.expected_value fun ω => if B ω then -Real.log (q (Y ω)) else -Real.log (1 - q (Y ω)) := by
  refine (entropy_bound_by_fiberwise_log_sum μ hμ B Y q hq).trans_eq ?_
  rw [Finset.sum_add_distrib, fiber_sum_reindexing_fiberwise_entropy_bound μ B Y (fun y => -Real.log (q y)),
    fiber_sum_reindexing_fiberwise_entropy_bound μ (fun ω => ¬ B ω) Y (fun y => -Real.log (1 - q y))]
  unfold finitely_supported_weighted_measure.expected_value
  rw [← Finset.sum_filter_add_sum_filter_not μ.supp B]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω hω => ?_ <;> simp only [Finset.mem_filter] at hω <;> simp [hω.2]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.fiberwise_entropy_bound
