module
public import Proofs.finite_measure_entropy
public import Proofs.entropy_pushforward_measure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.expectation_decomposition_and_injectivity
open Finset Real
open scoped Classical

variable {Ω α : Type}

theorem conditional_probability_subset_ratio (s t : Finset Ω) (height_one_spectrum_of_maximal : t ⊆ s) (Z : Ω → α) (z : α) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event (fun ω => Z ω = z ∧ ω ∈ t) =
      (#t / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).measure_of_event fun ω => Z ω = z := by
  rw [entropy_and_uniform_measure.uniform_measure_of_set, entropy_and_uniform_measure.uniform_measure_of_set]
  have key : (#(t.filter fun ω => Z ω = z) : ℝ) / #s =
      (#t / #s : ℝ) * (#(t.filter fun ω => Z ω = z) / #t) := by
    rcases Nat.eq_zero_or_pos #t with ht | ht
    · have : t = ∅ := card_eq_zero.1 ht
      simp [this]
    · have ht' : (#t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
  convert key using 3
  refine congrArg card ?_
  ext ω
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨height_one_spectrum_of_maximal h.1, h.2, h.1⟩⟩

theorem probability_sums_to_one (t : Finset Ω) (ht : t.Nonempty) (Z : Ω → α) {S : Finset α} (hS : t.image Z ⊆ S) :
    ∑ z ∈ S, (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).measure_of_event (fun ω => Z ω = z) = 1 := by
  simp only [entropy_and_uniform_measure.uniform_measure_of_set, ← sum_div]
  have is_unit_preserved_under_ring_map : ∀ ω ∈ t, Z ω ∈ S := fun ω hω => hS (mem_image_of_mem Z hω)
  have hcard : ∑ z ∈ S, (#(t.filter fun ω => Z ω = z) : ℝ) = #t := by
    exact_mod_cast (card_eq_sum_card_fiberwise is_unit_preserved_under_ring_map).symm
  rw [hcard, div_self (by exact_mod_cast ht.card_pos.ne')]

theorem expectation_decomposition_subset (s t : Finset Ω) (height_one_spectrum_of_maximal : t ⊆ s) (Z : Ω → α) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).entropy_of_map (fun ω => (Z ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).entropy_of_map Z + (#(s \ t) / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (s \ t)).entropy_of_map Z +
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).entropy_of_map (fun ω => decide (ω ∈ t)) := by
  set S := s.image Z
  rw [entropy_and_uniform_measure.entropy_finite_support_sum _ _ (s := S ×ˢ {true, false}) (by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      simp only [mem_product, mem_insert, mem_singleton]
      exact ⟨mem_image_of_mem Z hω, by cases decide (ω ∈ t) <;> simp⟩), sum_product,
    entropy_and_uniform_measure.entropy_finite_support_sum (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s) (fun ω => decide (ω ∈ t)) (s := {true, false})
      (fun b _ => by cases b <;> simp)]
  have hdiff : s \ t ⊆ s := sdiff_subset
  have hT : ∀ z, ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event fun ω => (Z ω, decide (ω ∈ t)) = (z, true)) =
      (#t / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).measure_of_event fun ω => Z ω = z := by
    intro z
    rw [← conditional_probability_subset_ratio s t height_one_spectrum_of_maximal Z z]
    unfold finitely_supported_weighted_measure.measure_of_event
    exact sum_congr (by ext ω; simp) fun _ _ => rfl
  have hF : ∀ z, ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event fun ω => (Z ω, decide (ω ∈ t)) = (z, false)) =
      (#(s \ t) / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (s \ t)).measure_of_event fun ω => Z ω = z := by
    intro z
    rw [← conditional_probability_subset_ratio s (s \ t) hdiff Z z]
    unfold finitely_supported_weighted_measure.measure_of_event
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_sdiff, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Prod.mk.injEq, decide_eq_false_iff_not]
    tauto
  have h_subset_2 : ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event fun ω => decide (ω ∈ t) = true) = #t / #s := by
    rw [entropy_and_uniform_measure.uniform_measure_of_set]
    simp only [decide_eq_true_eq]
    have h_filter_eq : (s.filter fun ω => ω ∈ t) = t := by
      ext ω
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨height_one_spectrum_of_maximal h, h⟩⟩
    rw [h_filter_eq]
  have h_finite_int_field : ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event fun ω => decide (ω ∈ t) = false) = #(s \ t) / #s := by
    rw [entropy_and_uniform_measure.uniform_measure_of_set]
    simp only [decide_eq_false_iff_not]
    have h_filter_eq : (s.filter fun ω => ω ∉ t) = s \ t := by
      ext ω
      simp [mem_sdiff]
    rw [h_filter_eq]
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ (u : Finset Ω), u ⊆ s → ∑ z ∈ S, negMulLog ((#u / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection u).measure_of_event fun ω => Z ω = z) =
      (#u / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection u).entropy_of_map Z + negMulLog (#u / #s : ℝ) := by
    intro u hus
    have support_image_subset : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection u).supp.image Z ⊆ S := image_subset_image hus
    rw [entropy_and_uniform_measure.entropy_finite_support_sum _ _ support_image_subset, mul_sum]
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul]
    rw [add_comm]
    congr 1
    rcases u.eq_empty_or_nonempty with hu | hu
    · simp [hu]
    · rw [probability_sums_to_one u hu Z support_image_subset, one_mul]
  simp only [sum_insert (show true ∉ ({false} : Finset Bool) by simp), sum_singleton, hT, hF, h_subset_2, h_finite_int_field]
  rw [sum_add_distrib, valuation_bound_estimate_discriminant_solution_decomposition t height_one_spectrum_of_maximal, valuation_bound_estimate_discriminant_solution_decomposition (s \ t) hdiff]
  ring

theorem pushforward_injective_invariance_fiber_counting_and_pushforward {β : Type} (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    μ.entropy_of_map (fun ω => f (X ω)) = μ.entropy_of_map X := by
  rw [entropy_and_uniform_measure.entropy_finite_support_sum μ (fun ω => f (X ω)) (s := (μ.supp.image X).image f) ?_,
    entropy_and_uniform_measure.entropy_finite_support_sum μ X (s := μ.supp.image X) ?_, sum_image fun x _ y _ h => hf h]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold finitely_supported_weighted_measure.measure_of_event
    exact sum_congr (by ext ω; simp [hf.eq_iff]) fun _ _ => rfl
  · intro y hy
    simp only [mem_image] at hy ⊢
    obtain ⟨ω, hω, rfl⟩ := hy
    exact ⟨ω, hω, rfl⟩
  · intro y hy
    simpa using hy

theorem joint_expectation_decomposition {β : Type} (s t : Finset Ω) (height_one_spectrum_of_maximal : t ⊆ s) (X : Ω → α) (Y : Ω → β) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals X Y + (#(s \ t) / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (s \ t)).conditional_entropy_entropy_mutual_information_fundamentals X Y := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  have h_final_property : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).entropy_of_map (fun ω => (X ω, (Y ω, decide (ω ∈ t)))) =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).entropy_of_map (fun ω => ((X ω, Y ω), decide (ω ∈ t))) := by
    have h := pushforward_injective_invariance_fiber_counting_and_pushforward (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s) (fun ω => ((X ω, Y ω), decide (ω ∈ t)))
      (f := fun p : (α × β) × Bool => (p.1.1, (p.1.2, p.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    exact h
  rw [h_final_property, expectation_decomposition_subset s t height_one_spectrum_of_maximal (fun ω => (X ω, Y ω)), expectation_decomposition_subset s t height_one_spectrum_of_maximal Y]
  ring

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.expectation_decomposition_and_injectivity
