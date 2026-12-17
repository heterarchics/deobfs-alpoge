module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_fiber_decomposition
open Finset
open scoped Classical

variable {Ω α γ : Type}

private lemma measure_nonneg_entropy_measure_bound {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  sum_nonneg fun ω _ => hμ.1 ω

private lemma measure_monotone_event {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun ω _ hω => h ω hω) fun ω _ _ => hμ.1 ω

private lemma measure_as_sum_over_support (μ : finitely_supported_weighted_measure Ω) (E : Ω → Prop) :
    μ.measure_of_event E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  simp [finitely_supported_weighted_measure.measure_of_event, sum_filter]

private lemma measure_fiber_decomposition_2 (μ : finitely_supported_weighted_measure Ω) (W : Ω → γ) (E : Ω → Prop) :
    μ.measure_of_event E = ∑ w ∈ μ.supp.image W, μ.measure_of_event (fun ω => W ω = w ∧ E ω) := by
  have is_unit_preserved_under_ring_map : ∀ ω ∈ μ.supp.filter E, W ω ∈ μ.supp.image W :=
    fun ω hω => mem_image_of_mem W (mem_filter.1 hω).1
  unfold finitely_supported_weighted_measure.measure_of_event
  rw [← sum_fiberwise_of_maps_to is_unit_preserved_under_ring_map]
  refine sum_congr rfl fun w _ => ?_
  rw [filter_filter]
  exact sum_congr (by ext ω; simp [and_comm]) fun _ _ => rfl

theorem measure_product_bound_measure_fiber_decomposition (μ : finitely_supported_weighted_measure Ω) (W : Ω → γ) (T : Ω → α) (τ : γ → α) (G : γ → Prop) {κ : ℝ}
    (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (hκ : 0 ≤ κ) (h : κ ≤ μ.measure_of_event fun ω => T ω = τ (W ω) ∧ G (W ω)) :
    κ ^ 2 ≤ (μ.indicator_embed W).measure_of_event fun x => T x.1 = T x.2 ∧ G (W x.1) := by
  set good : Ω → Prop := fun ω => T ω = τ (W ω) ∧ G (W ω) with cone_satisfaction_2
  set p : γ → ℝ := fun w => μ.measure_of_event fun ω => W ω = w with hp
  set a : γ → ℝ := fun w => μ.measure_of_event fun ω => W ω = w ∧ good ω with ha
  set mapped_sub := μ.supp.image W with h_zero_locus_prop
  have hsum : μ.measure_of_event good = ∑ w ∈ mapped_sub, a w := measure_fiber_decomposition_2 μ W good
  have house_one_le_one_house_function_and_theta_polynomials : ∑ w ∈ mapped_sub, p w = 1 := by
    have := measure_fiber_decomposition_2 μ W (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    simpa [finitely_supported_weighted_measure.measure_of_event] using hμ.2
  have ha0 : ∀ w, 0 ≤ a w := fun w => measure_nonneg_entropy_measure_bound hμ _
  have hap : ∀ w, a w ≤ p w := fun w => measure_monotone_event hμ fun ω hω => hω.1
  have h_indicator_eval : ∑ w ∈ mapped_sub, a w ^ 2 / p w ≤ (μ.indicator_embed W).measure_of_event fun x => T x.1 = T x.2 ∧ G (W x.1) := by
    have hsub : ∑ x ∈ (μ.supp ×ˢ μ.supp).filter (fun x => good x.1 ∧ good x.2 ∧ W x.1 = W x.2),
          μ.w x.1 * μ.w x.2 / p (W x.1) ≤ (μ.indicator_embed W).measure_of_event fun x => T x.1 = T x.2 ∧ G (W x.1) := by
      unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.indicator_embed
      simp only
      rw [filter_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro x hx
        simp only [mem_filter, cone_satisfaction_2] at hx ⊢
        obtain ⟨hx0, ⟨h1, g1⟩, ⟨h2, _⟩, hW⟩ := hx
        exact ⟨hx0, hW, by rw [h1, h2, hW], g1⟩
      · intro x _ _
        exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (measure_nonneg_entropy_measure_bound hμ _)
    refine le_trans (le_of_eq ?_) hsub
    rw [sum_filter, sum_product]
    have opaque_X_property_from_group_data : ∀ ω₁ ∈ μ.supp, (∑ ω₂ ∈ μ.supp, if good (ω₁, ω₂).1 ∧ good (ω₁, ω₂).2 ∧ W (ω₁, ω₂).1 = W (ω₁, ω₂).2
        then μ.w (ω₁, ω₂).1 * μ.w (ω₁, ω₂).2 / p (W (ω₁, ω₂).1) else 0)
        = if good ω₁ then μ.w ω₁ / p (W ω₁) * a (W ω₁) else 0 := by
      intro ω₁ _
      by_cases hg : good ω₁
      · simp only [hg, true_and, ite_true]
        rw [ha]
        dsimp only
        rw [measure_as_sum_over_support, mul_sum]
        refine sum_congr rfl fun ω₂ _ => ?_
        by_cases h2 : good ω₂ ∧ W ω₁ = W ω₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.2.symm, h2.1⟩)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false fun h' => h2 ⟨h'.2, h'.1.symm⟩), mul_zero]
      · simp [hg]
    rw [sum_congr rfl opaque_X_property_from_group_data]
    have is_unit_preserved_under_ring_map : ∀ ω ∈ μ.supp, W ω ∈ mapped_sub := fun ω hω => mem_image_of_mem W hω
    rw [← sum_fiberwise_of_maps_to is_unit_preserved_under_ring_map]
    refine sum_congr rfl fun w _ => ?_
    have last_component_2 : ∀ ω ∈ μ.supp.filter (fun ω => W ω = w),
        (if good ω then μ.w ω / p (W ω) * a (W ω) else 0) = (if good ω then μ.w ω else 0) * (a w / p w) := by
      intro ω hω
      have hw := (mem_filter.1 hω).2
      split_ifs
      · rw [hw]
        ring
      · ring
    rw [sum_congr rfl last_component_2, ← sum_mul]
    have bilinear_form_add_left_pointwise_product_bilinear_shift : ∑ ω ∈ μ.supp.filter (fun ω => W ω = w), (if good ω then μ.w ω else 0) = a w := by
      rw [sum_filter, ha]
      dsimp only
      rw [measure_as_sum_over_support]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : W ω = w <;> by_cases h2 : good ω <;> simp [h1, h2]
    rw [bilinear_form_add_left_pointwise_product_bilinear_shift]
    ring
  set S := mapped_sub.filter fun w => 0 < p w with hS
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ w ∈ mapped_sub, w ∉ S → a w = 0 := by
    intro w hw w_in_s
    have h_submodule_pow_le : p w ≤ 0 := by
      by_contra hc
      exact w_in_s (mem_filter.2 ⟨hw, lt_of_not_ge hc⟩)
    exact le_antisymm ((hap w).trans h_submodule_pow_le) (ha0 w)
  have base_sieve_def : ∑ w ∈ mapped_sub, a w = ∑ w ∈ S, a w := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun w hw => ?_
    split_ifs with h_submodule_pow_le
    · rfl
    · exact house_zero_eq_zero_house_function_and_theta_polynomials w hw (fun w_in_s => h_submodule_pow_le (mem_filter.1 w_in_s).2)
  have sum_subset_bound : ∑ w ∈ S, a w ^ 2 / p w ≤ ∑ w ∈ mapped_sub, a w ^ 2 / p w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => div_nonneg (sq_nonneg _) (measure_nonneg_entropy_measure_bound hμ _)
  have hpS : ∑ w ∈ S, p w ≤ 1 := house_one_le_one_house_function_and_theta_polynomials ▸
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => measure_nonneg_entropy_measure_bound hμ _
  have h_kappa_le_s : κ ≤ ∑ w ∈ S, a w := h.trans (hsum.trans base_sieve_def).le
  have hcs : (∑ w ∈ S, a w) ^ 2 ≤ ∑ w ∈ S, a w ^ 2 / p w := by
    rcases S.eq_empty_or_nonempty with h_house_bound_5 | nonempty_set
    · simp [h_house_bound_5]
    have hpos : 0 < ∑ w ∈ S, p w := sum_pos (fun w hw => (mem_filter.1 hw).2) nonempty_set
    have := sq_sum_div_le_sum_sq_div S a (g := p) fun w hw => (mem_filter.1 hw).2
    calc (∑ w ∈ S, a w) ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 / ∑ w ∈ S, p w :=
          le_div_self (sq_nonneg _) hpos hpS
      _ ≤ _ := this
  calc κ ^ 2 ≤ (∑ w ∈ S, a w) ^ 2 := pow_le_pow_left₀ hκ h_kappa_le_s 2
    _ ≤ _ := hcs.trans (sum_subset_bound.trans h_indicator_eval)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_fiber_decomposition
