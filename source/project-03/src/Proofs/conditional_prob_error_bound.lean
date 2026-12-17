module
public import Proofs.pushforward_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.finitely_supported_weighted_measure.conditional_probability_and_error_bounds
open Finset Real
open scoped Classical
variable {Ω α G : Type}

def conditional_probability_conditional_probability_and_error_bounds (μ : finitely_supported_weighted_measure Ω) (x : Ω → G) (al : Ω → α) (g : G) (a : α) : ℝ :=
  μ.measure_of_event (fun ω => x ω = g ∧ al ω = a) / μ.measure_of_event (fun ω => al ω = a)

def map_maximizer [Nonempty G] (μ : finitely_supported_weighted_measure Ω) (x : Ω → G) (al : Ω → α) (a : α) : G :=
  if h : (μ.supp.image x).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => conditional_probability_conditional_probability_and_error_bounds μ x al g a) h)
  else Classical.arbitrary G

def error_probability [Nonempty G] (μ : finitely_supported_weighted_measure Ω) (x : Ω → G) (al : Ω → α) (a : α) : ℝ :=
  1 - conditional_probability_conditional_probability_and_error_bounds μ x al (map_maximizer μ x al a) a


theorem sum_conditional_probs_leq_marginal {μ : finitely_supported_weighted_measure Ω} (hw : ∀ ω, 0 ≤ μ.w ω) (x : Ω → G) (al : Ω → α) (T : Finset G) (a : α) :
    ∑ g ∈ T, μ.measure_of_event (fun ω => x ω = g ∧ al ω = a) ≤ μ.measure_of_event (fun ω => al ω = a) := by
  have is_unit_preserved_under_ring_map : ∀ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), x ω ∈ T := by
    intro ω h; simp only [mem_filter] at h; exact h.2.2
  calc ∑ g ∈ T, μ.measure_of_event (fun ω => x ω = g ∧ al ω = a)
      = ∑ g ∈ T, ∑ ω ∈ (μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T)).filter (fun ω => x ω = g), μ.w ω := by
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold measure_of_event
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3, h2 ▸ hg⟩, h2⟩
        · rintro ⟨⟨h1, h3, _⟩, h2⟩; exact ⟨h1, h2, h3⟩
    _ = ∑ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), μ.w ω := Finset.sum_fiberwise_of_maps_to is_unit_preserved_under_ring_map _
    _ ≤ μ.measure_of_event (fun ω => al ω = a) := by
        unfold measure_of_event
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω h; simp only [mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩

theorem measure_partition_by_alpha (μ : finitely_supported_weighted_measure Ω) (al : Ω → α) (E : Ω → Prop) :
    μ.measure_of_event E = ∑ a ∈ μ.supp.image al, μ.measure_of_event (fun ω => E ω ∧ al ω = a) := by
  have is_unit_preserved_under_ring_map : ∀ ω ∈ μ.supp.filter E, al ω ∈ μ.supp.image al := by
    intro ω h; simp only [mem_filter] at h; exact mem_image_of_mem al h.1
  unfold measure_of_event
  rw [← Finset.sum_fiberwise_of_maps_to is_unit_preserved_under_ring_map μ.w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp only [mem_filter]; tauto

variable [Nonempty G] (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (x : Ω → G) (al : Ω → α)
include hμ

omit [Nonempty G] in
theorem conditional_prob_bounded (g : G) (a : α) : 0 ≤ conditional_probability_conditional_probability_and_error_bounds μ x al g a ∧ conditional_probability_conditional_probability_and_error_bounds μ x al g a ≤ 1 := by
  refine ⟨div_nonneg (pushforward_entropy_formulas.measure_nonneg_entropy_measure_bound μ hμ.1 _) (pushforward_entropy_formulas.measure_nonneg_entropy_measure_bound μ hμ.1 _), ?_⟩
  have := sum_conditional_probs_leq_marginal hμ.1 x al {g} a
  rw [Finset.sum_singleton] at this
  exact div_le_one_of_le₀ this (pushforward_entropy_formulas.measure_nonneg_entropy_measure_bound μ hμ.1 _)

omit [Nonempty G] in
theorem sum_conditional_probs_leq_one (T : Finset G) (a : α) : ∑ g ∈ T, conditional_probability_conditional_probability_and_error_bounds μ x al g a ≤ 1 := by
  unfold conditional_probability_conditional_probability_and_error_bounds
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_conditional_probs_leq_marginal hμ.1 x al T a) (pushforward_entropy_formulas.measure_nonneg_entropy_measure_bound μ hμ.1 _)

omit [Nonempty G] in
theorem conditional_prob_positive_on_support {ω : Ω} (h : ω ∈ μ.supp) (hw : 0 < μ.w ω) : 0 < conditional_probability_conditional_probability_and_error_bounds μ x al (x ω) (al ω) := by
  exact div_pos (lt_of_lt_of_le hw (pushforward_entropy_formulas.single_point_weight_le_conditional μ hμ.1 h (E := fun ω' => x ω' = x ω ∧ al ω' = al ω) ⟨rfl, rfl⟩))
    (lt_of_lt_of_le hw (pushforward_entropy_formulas.single_point_weight_le_conditional μ hμ.1 h (E := fun ω' => al ω' = al ω) rfl))

omit hμ in
theorem conditional_prob_leq_one_minus_error {ω : Ω} (h : ω ∈ μ.supp) :
    conditional_probability_conditional_probability_and_error_bounds μ x al (x ω) (al ω) ≤ 1 - error_probability μ x al (al ω) := by
  have kernel_nonzero : (μ.supp.image x).Nonempty := ⟨x ω, mem_image_of_mem x h⟩
  unfold error_probability map_maximizer
  simp only [kernel_nonzero, ↓reduceDIte, sub_sub_cancel]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => conditional_probability_conditional_probability_and_error_bounds μ x al g (al ω)) kernel_nonzero)).2 (x ω)
    (mem_image_of_mem x h)

theorem non_maximizer_prob_leq_error {ω : Ω} (hx : x ω ≠ map_maximizer μ x al (al ω)) :
    conditional_probability_conditional_probability_and_error_bounds μ x al (x ω) (al ω) ≤ error_probability μ x al (al ω) := by
  have := sum_conditional_probs_leq_one μ hμ x al {x ω, map_maximizer μ x al (al ω)} (al ω)
  rw [Finset.sum_pair hx] at this
  unfold error_probability
  linarith

theorem error_weighted_sum_equals_measure (S : α → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if S (al ω) then error_probability μ x al (al ω) else 0) =
      μ.measure_of_event (fun ω => S (al ω) ∧ x ω ≠ map_maximizer μ x al (al ω)) := by
  rw [pushforward_entropy_formulas.pushforward_expectation μ al (fun a => if S a then error_probability μ x al a else 0),
    measure_partition_by_alpha μ al]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, ↓reduceIte]
    have hsplit : μ.measure_of_event (fun ω => al ω = a) = μ.measure_of_event (fun ω => x ω = map_maximizer μ x al a ∧ al ω = a) +
        μ.measure_of_event (fun ω => (S (al ω) ∧ x ω ≠ map_maximizer μ x al (al ω)) ∧ al ω = a) := by
      unfold measure_of_event
      rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter fun ω => al ω = a)
        (fun ω => x ω = map_maximizer μ x al a)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h1, ⟨hS, h2⟩, rfl⟩
        · rintro ⟨h1, ⟨_, h2⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    have hm := pushforward_entropy_formulas.measure_nonneg_entropy_measure_bound μ hμ.1 (fun ω => x ω = map_maximizer μ x al a ∧ al ω = a)
    have hr := pushforward_entropy_formulas.measure_nonneg_entropy_measure_bound μ hμ.1 (fun ω => (S (al ω) ∧ x ω ≠ map_maximizer μ x al (al ω)) ∧ al ω = a)
    unfold error_probability conditional_probability_conditional_probability_and_error_bounds
    rcases eq_or_ne (μ.measure_of_event fun ω => al ω = a) 0 with h0 | h0
    · rw [h0, zero_mul]; linarith
    · have : μ.measure_of_event (fun ω => al ω = a) * (1 - μ.measure_of_event (fun ω => x ω = map_maximizer μ x al a ∧ al ω = a) /
          μ.measure_of_event (fun ω => al ω = a)) =
          μ.measure_of_event (fun ω => al ω = a) - μ.measure_of_event (fun ω => x ω = map_maximizer μ x al a ∧ al ω = a) := by
        field_simp
      linarith
  · simp only [hS, ↓reduceIte, mul_zero]
    unfold measure_of_event
    refine (Finset.sum_eq_zero fun ω h => ?_).symm
    simp only [mem_filter] at h
    exact absurd (h.2.2 ▸ h.2.1.1) hS
