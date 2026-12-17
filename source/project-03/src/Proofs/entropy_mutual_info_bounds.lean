module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_mutual_info_bounds
open Finset Real
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

theorem finset_sum_fiber_decomposition (s : Finset Ω) (w : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ a ∈ s.image X, g a * ∑ ω ∈ s with X ω = a, w ω = ∑ ω ∈ s, w ω * g (X ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := s.image X) (fun ω hω => Finset.mem_image_of_mem X hω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.mp hω).2, mul_comm]

theorem entropy_formula_entropy_mutual_info_bounds (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) :
    μ.entropy_of_map X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.measure_of_event fun ω' => X ω' = X ω) := by
  rw [finitely_supported_weighted_measure.entropy_of_map, ← finset_sum_fiber_decomposition μ.supp μ.w X (fun a => -Real.log (μ.measure_of_event fun ω' => X ω' = a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog, finitely_supported_weighted_measure.measure_of_event]
  ring

theorem conditional_mutual_info_formula (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y = ∑ ω ∈ μ.supp, μ.w ω *
      (Real.log (μ.measure_of_event fun ω' => Y ω' = Y ω) - Real.log (μ.measure_of_event fun ω' => X ω' = X ω ∧ Y ω' = Y ω)) := by
  rw [finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals, entropy_formula_entropy_mutual_info_bounds, entropy_formula_entropy_mutual_info_bounds, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  ring

theorem conditional_mutual_info_bound_entropy_mutual_info_bounds (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (Y : Ω → β) (Q : α → Ω → ℝ) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals)
    (hQ : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → ∀ a, Q a ω = Q a ω')
    (house_nonneg_house_function_and_theta_polynomials : ∀ ω ∈ μ.supp, ∀ a, 0 ≤ Q a ω)
    (hsum : ∀ ω ∈ μ.supp, ∑ a ∈ (μ.supp.filter fun ω' => Y ω' = Y ω).image X, Q a ω ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) ω) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) := by
  have hw := hμ.1
  set indexed_family_pullback_along_sigma : Ω → ℝ := fun ω => μ.measure_of_event fun ω' => Y ω' = Y ω with p_minus_y_bound
  set normalized_sq_norm : Ω → ℝ := fun ω => μ.measure_of_event fun ω' => X ω' = X ω ∧ Y ω' = Y ω with set_def
  have existence_special_eigenvector : ∀ ω ∈ μ.supp, μ.w ω * (Real.log (indexed_family_pullback_along_sigma ω) - Real.log (normalized_sq_norm ω)) ≤
      μ.w ω * -Real.log (Q (X ω) ω) + (μ.w ω * (Q (X ω) ω * indexed_family_pullback_along_sigma ω / normalized_sq_norm ω) - μ.w ω) := by
    intro ω hω
    rcases (hw ω).eq_or_lt with h0 | hwp
    · rw [← h0]; simp
    have h1 : 0 < normalized_sq_norm ω := lt_of_lt_of_le hwp
      (Finset.single_le_sum (f := μ.w) (fun i _ => hw i) (by simp [hω]))
    have h2 : normalized_sq_norm ω ≤ indexed_family_pullback_along_sigma ω := Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω' h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) (fun i _ _ => hw i)
    have h3 := hpos ω hω hwp
    have ht : 0 < Q (X ω) ω * indexed_family_pullback_along_sigma ω / normalized_sq_norm ω := div_pos (mul_pos h3 (h1.trans_le h2)) h1
    have hl := Real.log_le_sub_one_of_pos ht
    rw [Real.log_div (mul_pos h3 (h1.trans_le h2)).ne' h1.ne', Real.log_mul h3.ne' (h1.trans_le h2).ne'] at hl
    nlinarith
  have last_component_2 : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * indexed_family_pullback_along_sigma ω / normalized_sq_norm ω) ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
      (fun ω hω => Finset.mem_image_of_mem Y hω)]
    calc _ ≤ ∑ b ∈ μ.supp.image Y, ∑ ω ∈ μ.supp with Y ω = b, μ.w ω := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨omega_singleton, h_extra_50, rfl⟩ := Finset.mem_image.mp hb
          set s := μ.supp.filter fun ω => Y ω = Y omega_singleton with hs
          set c : α → ℝ := fun a => ∑ ω ∈ s with X ω = a, μ.w ω with hc
          have log_height_bound_2 : ∀ ω ∈ s, μ.w ω * (Q (X ω) ω * indexed_family_pullback_along_sigma ω / normalized_sq_norm ω) =
              (∑ ω ∈ s, μ.w ω) * (μ.w ω * (Q (X ω) omega_singleton / c (X ω))) := by
            intro ω h_last_16
            obtain ⟨hω, hY⟩ := Finset.mem_filter.mp h_last_16
            have e1 : indexed_family_pullback_along_sigma ω = ∑ ω ∈ s, μ.w ω := by
              simp only [p_minus_y_bound, finitely_supported_weighted_measure.measure_of_event, hs, hY]
            have e2 : normalized_sq_norm ω = c (X ω) := by
              simp only [set_def, finitely_supported_weighted_measure.measure_of_event, hc, hs, Finset.filter_filter, hY]
              congr 1
              ext ω'
              simp only [Finset.mem_filter]
              tauto
            rw [e1, e2, hQ ω hω omega_singleton h_extra_50 hY]
            ring
          rw [Finset.sum_congr rfl log_height_bound_2, ← Finset.mul_sum]
          have hP : 0 ≤ ∑ ω ∈ s, μ.w ω := Finset.sum_nonneg fun i _ => hw i
          refine mul_le_of_le_one_right hP ?_
          rw [← finset_sum_fiber_decomposition s μ.w X (fun a => Q a omega_singleton / c a)]
          refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hsum omega_singleton h_extra_50)
          rcases eq_or_ne (c a) 0 with h | h
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, h, mul_zero]
            exact house_nonneg_house_function_and_theta_polynomials omega_singleton h_extra_50 a
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, div_mul_cancel₀ _ h]
      _ = 1 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem Y hω)]
          exact hμ.2
  rw [conditional_mutual_info_formula]
  calc _ ≤ ∑ ω ∈ μ.supp, (μ.w ω * -Real.log (Q (X ω) ω) +
        (μ.w ω * (Q (X ω) ω * indexed_family_pullback_along_sigma ω / normalized_sq_norm ω) - μ.w ω)) := Finset.sum_le_sum existence_special_eigenvector
    _ = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) +
        (∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * indexed_family_pullback_along_sigma ω / normalized_sq_norm ω) - ∑ ω ∈ μ.supp, μ.w ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ _ := by rw [hμ.2]; linarith

theorem prod_measure_is_probability {μ₁ : finitely_supported_weighted_measure Ω₁} {μ₂ : finitely_supported_weighted_measure Ω₂} (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) : (μ₁.finset_prod_x μ₂).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  show ∑ p ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w p.1 * μ₂.w p.2 = 1
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

theorem sum_measure_bound_by_card (μ : finitely_supported_weighted_measure Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (T : Finset α) (E : Ω → Prop) :
    ∑ a ∈ T, μ.measure_of_event (fun ω => X ω = a ∧ E ω) ≤ μ.measure_of_event E := by
  set s := μ.supp.filter fun ω => E ω ∧ X ω ∈ T
  have e : ∀ a ∈ T, μ.measure_of_event (fun ω => X ω = a ∧ E ω) = ∑ ω ∈ s with X ω = a, μ.w ω := by
    intro a ha
    unfold finitely_supported_weighted_measure.measure_of_event
    congr 1
    ext ω
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨h, rfl, hE⟩; exact ⟨⟨h, hE, ha⟩, rfl⟩
    · rintro ⟨⟨h, hE, _⟩, rfl⟩; exact ⟨h, rfl, hE⟩
  rw [Finset.sum_congr rfl e]
  calc _ = ∑ ω ∈ s, μ.w ω := by
        convert Finset.sum_fiberwise_of_maps_to (g := X) (s := s) (t := T)
          (fun ω hω => by simp only [s, Finset.mem_filter] at hω; exact hω.2.2) μ.w
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω h => by simp only [s, Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩) (fun i _ _ => hμ i)

theorem measure_positive_on_support (μ : finitely_supported_weighted_measure Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hw : 0 < μ.w ω) (hE : E ω) : 0 < μ.measure_of_event E :=
  lt_of_lt_of_le hw (Finset.single_le_sum (f := μ.w) (fun i _ => hμ i)
    (by simp only [Finset.mem_filter]; exact ⟨hω, hE⟩))

theorem measure_monotone_event (μ : finitely_supported_weighted_measure Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun i _ _ => hμ i)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_mutual_info_bounds
