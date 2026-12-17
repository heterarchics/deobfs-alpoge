module
public import Proofs.finite_measure_entropy

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.fiber_sum_cardinality
open Finset
open scoped Classical

variable {Ω₁ Ω₂ alg_closed_field γ : Type}

theorem sum_decomposition_over_product_fibers (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset alg_closed_field) (W : Ω₁ × Ω₂ → γ)
    (f : (Ω₁ × Ω₂ × alg_closed_field) × (Ω₁ × Ω₂ × alg_closed_field) → ℝ) :
    ∑ x ∈ ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).indicator_embed fun ω => W (ω.1, ω.2.1)).supp, f x =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) := by
  have hr : (∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        f ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c'))) =
      ∑ y ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2) ×ˢ (C ×ˢ C),
        f ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2)) := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => by rw [sum_product]
  rw [hr]
  refine sum_nbij' (fun x => (((x.1.1, x.1.2.1), (x.2.1, x.2.2.1)), (x.1.2.2, x.2.2.2)))
    (fun y => ((y.1.1.1, y.1.1.2, y.2.1), (y.1.2.1, y.1.2.2, y.2.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
  · intro x hx
    simp only [finitely_supported_weighted_measure.indicator_embed, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, mem_filter, mem_product] at hx ⊢
    tauto
  · intro y hy
    simp only [finitely_supported_weighted_measure.indicator_embed, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, mem_filter, mem_product] at hy ⊢
    tauto

theorem cardinality_bound_via_good_filter (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset alg_closed_field) (W : Ω₁ × Ω₂ → γ)
    (G : Ω₁ → Ω₂ → Ω₁ → Ω₂ → Prop) (H : Ω₁ → alg_closed_field → Prop) (good : Ω₁ → Prop)
    (cone_satisfaction_2 : ∀ a, good a → (#C : ℝ) ≤ 2 * #(C.filter (H a))) :
    ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).indicator_embed fun ω => W (ω.1, ω.2.1)).measure_of_event
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ good x.1.1) ≤
      2 * ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).indicator_embed fun ω => W (ω.1, ω.2.1)).measure_of_event
        (fun x => G x.1.1 x.1.2.1 x.2.1 x.2.2.1 ∧ H x.1.1 x.1.2.2) := by
  set ν := (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).indicator_embed fun ω => W (ω.1, ω.2.1) with hν
  set wt : Ω₁ × Ω₂ → ℝ := fun p => (1 / #(A ×ˢ B ×ˢ C) * (1 / #(A ×ˢ B ×ˢ C))) /
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).measure_of_event (fun ω => W (ω.1, ω.2.1) = W p) with hwt
  have wt_nonneg : ∀ p, 0 ≤ wt p := fun p => div_nonneg (by positivity)
    (sum_nonneg fun _ _ => by simp only [finitely_supported_weighted_measure.uniformly_bounded_finite_collection]; positivity)
  have hw : ∀ x, ν.w x = wt (x.1.1, x.1.2.1) := fun x => rfl
  have h_norm_sq_bound : ∀ E : (Ω₁ × Ω₂ × alg_closed_field) × (Ω₁ × Ω₂ × alg_closed_field) → Prop, ν.measure_of_event E =
      ∑ p ∈ ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun p => W p.1 = W p.2), ∑ c ∈ C, ∑ c' ∈ C,
        if E ((p.1.1, p.1.2, c), (p.2.1, p.2.2, c')) then wt p.1 else 0 := by
    intro E
    rw [finitely_supported_weighted_measure.measure_of_event, sum_filter, hν, sum_decomposition_over_product_fibers]
    rfl
  rw [h_norm_sq_bound, h_norm_sq_bound, mul_sum]
  refine sum_le_sum fun p _ => ?_
  dsimp only
  by_cases hG : G p.1.1 p.1.2 p.2.1 p.2.2
  · by_cases hg : good p.1.1
    · simp only [hG, hg, true_and, and_self, ite_true, sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
      have := cone_satisfaction_2 _ hg
      have h0 := wt_nonneg p.1
      have hc : (0 : ℝ) ≤ #C := by positivity
      nlinarith [mul_nonneg hc h0]
    · simp only [hG, hg, and_false, ite_false, sum_const_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp [wt_nonneg])
  · simp [hG]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.fiber_sum_cardinality
