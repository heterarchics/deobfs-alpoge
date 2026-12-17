module
public import Proofs.fiberwise_entropy_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_measure_bound
open Finset Real
open scoped Classical

private lemma measure_mono_entropy_measure_bound {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma measure_nonneg_entropy_measure_bound {Ω : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem entropy_bound_with_parameters (f_is_additive : entropy_axioms) {Ω δ γ : Type} (μ : finitely_supported_weighted_measure Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ)
    (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (det_bound_divisibility : μ.y_determines_x W (fun ω => (c ω, Z ω + V ω))) (ρ : ℝ) (t q : δ → ℝ)
    (height_of_finite_family_nonneg : ∀ l, 0 < t l) (height_eq_one_when_in_ring : ∀ l, t l < 1) (zero_character_bounded_denominator : ∀ l, 0 < q l) (integral_valued_implies_bounded_denominator : ∀ l, q l < 1) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) W ≤ ∑ l ∈ μ.supp.image c,
      ((μ.measure_of_event fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.measure_of_event fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.measure_of_event fun ω => c ω = l ∧ ρ < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.measure_of_event fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) := by
  let x : Ω → Prop := fun ω => ρ < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => (ρ < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, height_of_finite_family_nonneg, height_eq_one_when_in_ring, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator]
  have hdet' : μ.y_determines_x W Y := by
    intro ω hω ω' h_omega_ge_half h
    have := det_bound_divisibility ω hω ω' h_omega_ge_half h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have mixed_sub : μ.conditional_entropy_entropy_mutual_information_fundamentals x W ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals x Y := (f_is_additive μ x Y W hμ).2.2.2.1 hdet'
  have second_order_expansion_identity_derivation_extension := fiberwise_entropy_bound.entropy_bound_by_fiberwise_log_sum μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.measure_of_event fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.measure_of_event fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (measure_nonneg_entropy_measure_bound μ hμ _) (hnl y).1) (mul_nonneg (measure_nonneg_entropy_measure_bound μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  calc μ.conditional_entropy_entropy_mutual_information_fundamentals x W ≤ _ := mixed_sub.trans second_order_expansion_identity_derivation_extension
    _ ≤ _ := by convert step3 using 3
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Fintype.sum_Prop]
      have pair_second_component : Q (True, l) = q l := by simp [Q]
      have hQF : Q (False, l) = t l := by simp [Q]
      rw [pair_second_component, hQF]
      have n1 := hnl (True, l)
      have shift_two_3 := hnl (False, l)
      rw [pair_second_component] at n1
      rw [hQF] at shift_two_3
      have e1 : (μ.measure_of_event fun ω => x ω ∧ Y ω = (True, l)) ≤ μ.measure_of_event fun ω => c ω = l ∧ ρ < (Z ω : ℝ) :=
        measure_mono_entropy_measure_bound μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1⟩
      have e2 : (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤
          μ.measure_of_event fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        measure_mono_entropy_measure_bound μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have eval_rename_sum_inr_eq_aeval_map : (μ.measure_of_event fun ω => x ω ∧ Y ω = (False, l)) ≤
          μ.measure_of_event fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        measure_mono_entropy_measure_bound μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have bounded_rational_projection_from_linear_map : (μ.measure_of_event fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ μ.measure_of_event fun ω => c ω = l :=
        measure_mono_entropy_measure_bound μ hμ fun ω h => by
          simp only [Y, Prod.mk.injEq] at h
          exact h.2.2
      have f1 := mul_le_mul_of_nonneg_right e1 n1.1
      have f2 := mul_le_mul_of_nonneg_right e2 n1.2
      have parametric_hypotheses_imply_cardinality_bound := mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map shift_two_3.1
      have pair_four_eq_and := mul_le_mul_of_nonneg_right bounded_rational_projection_from_linear_map shift_two_3.2
      linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.entropy_measure_bound
