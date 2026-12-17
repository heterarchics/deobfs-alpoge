module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measurable_selection
open Finset Real
open scoped Classical

variable {Ω α γ : Type}

theorem measurable_selection_bound [Nonempty α] (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (W : Ω → γ) :
    ∃ m : γ → α, μ.measure_of_event (fun ω => X ω ≠ m (W ω)) ≤ (μ.indicator_embed W).measure_of_event (fun p => X p.1 ≠ X p.2) := by
  have hw := hμ.1
  obtain ⟨poly_over_mv_poly, h_meromorphic_entries⟩ : ∃ poly_over_mv_poly : γ → ℝ, ∀ b, poly_over_mv_poly b = μ.measure_of_event fun ω => W ω = b := ⟨_, fun _ => rfl⟩
  obtain ⟨h_kernel, h_norm_exists⟩ : ∃ h_kernel : α → γ → ℝ, ∀ a b, h_kernel a b = μ.measure_of_event fun ω => X ω = a ∧ W ω = b :=
    ⟨_, fun _ _ => rfl⟩
  have hex : ∀ b, ∃ a : α, ∀ ω ∈ μ.supp, W ω = b → h_kernel (X ω) b ≤ h_kernel a b := by
    intro b
    by_cases h : ((μ.supp.filter fun ω => W ω = b).image X).Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ (fun a => h_kernel a b) h
      exact ⟨a, fun ω hω hb => ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩))⟩
    · exact ⟨Classical.arbitrary α, fun ω hω hb =>
        absurd ⟨X ω, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩)⟩ h⟩
  choose m hm using hex
  refine ⟨m, ?_⟩
  have h_le_vanishing : ∀ a b, h_kernel a b ≤ poly_over_mv_poly b := fun a b => by
    rw [h_norm_exists, h_meromorphic_entries]; unfold finitely_supported_weighted_measure.measure_of_event
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω h => by
      simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) fun ω _ _ => hw ω
  have coeff_nonneg : ∀ a b, 0 ≤ h_kernel a b := fun a b => by
    rw [h_norm_exists]; exact Finset.sum_nonneg fun ω _ => hw ω
  have hinner : ∀ a b, (∑ ω' ∈ μ.supp, if W ω' = b ∧ X ω' ≠ a then μ.w ω' else 0) = poly_over_mv_poly b - h_kernel a b := by
    intro a b
    rw [h_meromorphic_entries, h_norm_exists, finitely_supported_weighted_measure.measure_of_event, finitely_supported_weighted_measure.measure_of_event, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h1 : W ω' = b <;> by_cases h2 : X ω' = a <;> simp [h1, h2]
  have h_indicator_eval : (μ.indicator_embed W).measure_of_event (fun p => X p.1 ≠ X p.2) =
      ∑ ω ∈ μ.supp, μ.w ω / poly_over_mv_poly (W ω) * (poly_over_mv_poly (W ω) - h_kernel (X ω) (W ω)) := by
    unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.indicator_embed
    simp only
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [h_meromorphic_entries]
    simp only [eq_comm (a := W ω'), ne_comm (a := X ω')]
    split_ifs <;> ring
  rw [h_indicator_eval]
  calc μ.measure_of_event (fun ω => X ω ≠ m (W ω))
      = ∑ b ∈ μ.supp.image W, (poly_over_mv_poly b - h_kernel (m b) b) := by
        rw [finitely_supported_weighted_measure.measure_of_event, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := W)
          (t := μ.supp.image W) (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hinner]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : W ω = b
        · subst h1; simp
        · simp [h1]
    _ ≤ ∑ b ∈ μ.supp.image W, ∑ ω ∈ μ.supp with W ω = b, μ.w ω / poly_over_mv_poly b * (poly_over_mv_poly b - h_kernel (m b) b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have quadratic_form_bound_by_rank : ∑ ω ∈ μ.supp with W ω = b, μ.w ω = poly_over_mv_poly b := by rw [h_meromorphic_entries, finitely_supported_weighted_measure.measure_of_event]
        rw [quadratic_form_bound_by_rank]
        rcases (coeff_nonneg (m b) b).trans (h_le_vanishing (m b) b) |>.eq_or_lt with h0 | h0
        · have := h_le_vanishing (m b) b
          rw [← h0] at this ⊢
          have h' : h_kernel (m b) b = 0 := le_antisymm this (coeff_nonneg _ _)
          rw [h']; simp
        · rw [div_self h0.ne', one_mul]
    _ = ∑ ω ∈ μ.supp, μ.w ω / poly_over_mv_poly (W ω) * (poly_over_mv_poly (W ω) - h_kernel (m (W ω)) (W ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.supp.image W)
          (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω hω => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω) ((coeff_nonneg (X ω) (W ω)).trans (h_le_vanishing _ _)))
        linarith [hm (W ω) ω hω rfl]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measurable_selection
