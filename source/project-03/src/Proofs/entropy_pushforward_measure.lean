module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_and_uniform_measure
open Finset Real
open scoped Classical

variable {Ω Ω' Ω₁ Ω₂ alg_closed_field α β : Type}

theorem entropy_finite_support_sum (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) {s : Finset α} (hs : μ.supp.image X ⊆ s) :
    μ.entropy_of_map X = ∑ x ∈ s, negMulLog (μ.measure_of_event fun ω => X ω = x) := by
  unfold finitely_supported_weighted_measure.entropy_of_map
  refine sum_subset hs fun x _ hx => ?_
  have hempty : μ.supp.filter (fun ω => X ω = x) = ∅ := by
    refine filter_eq_empty_iff.2 fun ω hω hX => hx ?_
    exact mem_image.2 ⟨ω, hω, hX⟩
  simp [finitely_supported_weighted_measure.measure_of_event, hempty]

theorem entropy_congruence_of_pushforward (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') (X : Ω → α) (Y : Ω' → α)
    (h : ∀ E : α → Prop, (μ.measure_of_event fun ω => E (X ω)) = ν.measure_of_event fun ω => E (Y ω)) : μ.entropy_of_map X = ν.entropy_of_map Y := by
  rw [entropy_finite_support_sum μ X (subset_union_left (s₂ := ν.supp.image Y)),
    entropy_finite_support_sum ν Y (subset_union_right (s₁ := μ.supp.image X))]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]

theorem joint_entropy_congruence_of_pushforward (μ : finitely_supported_weighted_measure Ω) (ν : finitely_supported_weighted_measure Ω') (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : ∀ E : α × β → Prop, (μ.measure_of_event fun ω => E (X ω, Y ω)) = ν.measure_of_event fun ω => E (X' ω, Y' ω)) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y = ν.conditional_entropy_entropy_mutual_information_fundamentals X' Y' := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  rw [entropy_congruence_of_pushforward μ ν _ _ fun E => h E, entropy_congruence_of_pushforward μ ν Y Y' fun E => h fun p => E p.2]

theorem uniform_measure_of_set (s : Finset Ω) (E : Ω → Prop) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event E = #(s.filter E) / #s := by
  simp [finitely_supported_weighted_measure.measure_of_event, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, div_eq_mul_inv]

theorem independent_uniform_product_measure (A : Finset Ω₁) (B : Finset Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection A).finset_prod_x (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B)).measure_of_event E = #((A ×ˢ B).filter E) / (#A * #B) := by
  simp [finitely_supported_weighted_measure.measure_of_event, finitely_supported_weighted_measure.finset_prod_x, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, div_eq_mul_inv, mul_comm]

theorem triple_uniform_marginalizes_to_pair (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset alg_closed_field) (hC : C.Nonempty)
    (E : Ω₁ × Ω₂ → Prop) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).measure_of_event (fun ω => E (ω.1, ω.2.1)) = ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection A).finset_prod_x (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B)).measure_of_event E := by
  rw [uniform_measure_of_set, independent_uniform_product_measure]
  have hcard : #((A ×ˢ B ×ˢ C).filter fun ω => E (ω.1, ω.2.1)) = #((A ×ˢ B).filter E) * #C := by
    simp only [card_filter, sum_product, sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have valuation_compat_3 : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [hcard, card_product, card_product]
  push_cast
  rw [← mul_assoc, mul_div_mul_right _ _ valuation_compat_3]

theorem map_measure_fst_probability {γ : Type} (μ : finitely_supported_weighted_measure Ω) (W : Ω → γ) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) :
    ((μ.indicator_embed W).measure_of_event fun x => E x.1) = μ.measure_of_event E := by
  unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.indicator_embed
  simp only
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun ω₁ h₁ => ?_
  by_cases hE : E ω₁
  · simp only [hE, and_true, ite_true]
    set p := μ.measure_of_event fun ω => W ω = W ω₁ with poly_map_exists
    have hp : p = ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
      rw [poly_map_exists, finitely_supported_weighted_measure.measure_of_event, sum_filter]
      exact sum_congr rfl fun y _ => by simp only [eq_comm]
    have hle : μ.w ω₁ ≤ p :=
      single_le_sum (f := μ.w) (fun ω _ => hμ.1 ω) (mem_filter.2 ⟨h₁, rfl⟩)
    calc (∑ y ∈ μ.supp, if W ω₁ = W y then μ.w ω₁ * μ.w y / μ.measure_of_event (fun ω => W ω = W ω₁) else 0)
        = μ.w ω₁ / p * ∑ y ∈ μ.supp, if W ω₁ = W y then μ.w y else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          split_ifs
          · rw [poly_map_exists]
            ring
          · ring
      _ = μ.w ω₁ := by
          rw [← hp]
          by_cases hp0 : p = 0
          · rw [hp0, mul_zero]
            linarith [hμ.1 ω₁]
          · rw [div_mul_cancel₀ _ hp0]
  · simp [hE]

theorem map_fst_preserves_measure {γ : Type} (μ : finitely_supported_weighted_measure Ω) (W : Ω → γ) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) :
    ((μ.indicator_embed W).measure_of_event fun x => E x.2) = μ.measure_of_event E := by
  rw [← map_measure_fst_probability μ W hμ E]
  unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.indicator_embed
  simp only
  rw [filter_filter, filter_filter]
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2.1.symm, hx.2.2⟩
  · intro x hx
    simp only [mem_filter] at hx
    simp only [Prod.fst_swap, Prod.snd_swap, hx.2.1]
    ring

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_and_uniform_measure
