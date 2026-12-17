import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Finset Module
open scoped Classical

private theorem finite_place_div_approximation {L : Type} [Field L] [NumberField L] (w : FinitePlace L) {a b a' b' : L} (ha : a ≠ 0)
    (hb : b ≠ 0) (h₁ : w (a' - a) < w a) (h₂ : w (b' - b) < w b) : w (a' / b' - a / b) < w (a / b) := by
  have q_coeff_base : 0 < w a := FinitePlace.pos_iff.2 ha
  have bound_n_H : 0 < w b := FinitePlace.pos_iff.2 hb
  have hle : w b ≤ w b' := by
    have h := w.add_le b' (-(b' - b))
    rw [map_neg_eq_map, show b' + -(b' - b) = b by ring] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · exact absurd h₂ (not_lt.2 h)
  have h_w_b_pos : 0 < w b' := bound_n_H.trans_le hle
  have hb' : b' ≠ 0 := FinitePlace.pos_iff.1 h_w_b_pos
  have e : a' / b' - a / b = ((a' - a) * b + -(a * (b' - b))) / (b' * b) := by field_simp; ring
  have h := w.add_le ((a' - a) * b) (-(a * (b' - b)))
  rw [map_neg_eq_map, map_mul, map_mul] at h
  have h' : w ((a' - a) * b + -(a * (b' - b))) < w a * w b :=
    h.trans_lt (max_lt (mul_lt_mul_of_pos_right h₁ bound_n_H) (mul_lt_mul_of_pos_left h₂ q_coeff_base))
  rw [e, map_div₀, map_div₀, map_mul, div_lt_div_iff₀ (by positivity) bound_n_H]
  calc _ < w a * w b * w b := mul_lt_mul_of_pos_right h' bound_n_H
    _ ≤ w a * (w b' * w b) := by rw [mul_assoc]; gcongr

theorem valuation_and_height_implication_chain : matrix_bound_from_data → valuation_decrease_under_map_main_implication_chains_2 → relation_counting_bound_main_implication_chains_2 → log_height_inequality_main_implication_chains → ratio_approximation_bound_main_implication_chains := by
  intro main_composite_result_height_bounds valuation_decrease_under_map_main_implication_chains_3 relation_counting_bound_main_implication_chains_3 poly_q_implies_log_height_inequality K L _ _ _ _ s w p D M c Y P Q f hp hw hM hD hc hY hP hQ h
  have wp : 0 < w (p : L) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hl : 0 ≤ -Real.log (w (p : L)) := neg_nonneg.2 (Real.log_nonpos wp.le hw.le)
  set l := -Real.log (w (p : L)) with hl'
  let H : L[X] → K → Prop := fun G x => w (G.eval (s x)) ≤ w (G.eval (f x) - G.eval (s x))
  obtain ⟨G, hG, h_min_spec, term_wlvqbu⟩ : ∃ G : L[X], G.natDegree ≤ c ∧ (∀ x ∈ Y, G.eval (s x) ≠ 0) ∧
      Y.card ≤ 2 * (Y.filter (H G)).card := by
    have hsub : Y ⊆ Y.filter (H P) ∪ Y.filter (H Q) := by
      intro x hx
      by_contra hn
      simp only [mem_union, mem_filter, hx, true_and, not_or, H, not_le] at hn
      exact absurd (finite_place_div_approximation w (h x hx).1 (h x hx).2.1 hn.1 hn.2) (not_lt.2 (h x hx).2.2)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rcases le_total (Y.filter (H P)).card (Y.filter (H Q)).card with hh | hh
    · exact ⟨Q, hQ, fun x hx => (h x hx).2.1, by omega⟩
    · exact ⟨P, hP, fun x hx => (h x hx).1, by omega⟩
  set Y₁ := Y.filter (H G) with pos_def_preserved
  have h_filter_subset_2 : Y₁ ⊆ Y := filter_subset _ _
  let rel : K → K → Prop := fun x a => w (s x - s a) ≤ w (f x - s x)
  have rule_pair_list := relation_counting_bound_main_implication_chains_3 K Y₁ rel Y.card c hc hY term_wlvqbu (by
    intro T hT h_continuous_6
    by_contra hn
    push Not at hn
    have inv := Function.leftInverse_invFun s.injective
    obtain ⟨z, hz, hlt⟩ := valuation_decrease_under_map_main_implication_chains_3 L w G (T.image s) (fun z => f (Function.invFun s z))
      (by rw [card_image_of_injective _ s.injective]; omega)
      (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact h_min_spec x (h_filter_subset_2 (hT hx)))
      (by
        intro z hz z' hz' kernel_nonzero
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hz'
        simp only [inv x]
        exact not_le.1 (hn x hx a ha fun e => kernel_nonzero (by rw [e])))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    simp only [inv x] at hlt
    exact absurd hlt (not_lt.2 (mem_filter.1 (hT hx)).2))
  let nu : K × K → ℕ := fun q => (Y.filter fun x =>
    ¬ negation_equiv w ![(s x - s q.1) / s (q.2 - q.1), 1] ![(f x - s q.1) / s (q.2 - q.1), 1] < 1).card
  obtain ⟨q, hq, hmax⟩ := exists_max_image Y.offDiag nu (by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < Y.card by omega)
    exact ⟨(a, b), mem_offDiag.2 ⟨ha, hb, hab⟩⟩)
  refine ⟨q.1, q.2 - q.1, sub_ne_zero.2 (mem_offDiag.1 hq).2.2.symm, ?_⟩
  let I : K → Finset K := fun a => Y₁.filter fun x => x ≠ a ∧ rel x a
  have h_mult_jacobian : (0 : ℝ) ≤ (D : ℝ) / M := by positivity
  have loc : ∀ a ∈ Y₁, ((I a).card : ℝ) * l ≤ (2 * M + 1) * nu q * l + D / M * ∑ x ∈ Y, |Real.log (w (s x - s a))| := by
    intro a ha
    have kernel_nonzero : ∀ i ∈ I a, s i - s a ≠ 0 := fun i hi =>
      sub_ne_zero.2 fun e => (mem_filter.1 hi).2.1 (s.injective e)
    have := poly_q_implies_log_height_inequality L K w p D M (nu q) (I a) (fun x => s x - s a) hp hw hM kernel_nonzero
      (by
        intro i _ j _
        have e : (s i - s a) / (s j - s a) = s.toRatAlgHom ((i - a) / (j - a)) := by simp
        simp only [e]
        rw [minpoly.algHom_eq _ s.injective]
        exact (minpoly.natDegree_le _).trans hD)
      (by
        intro i hi
        have hi' := mem_filter.1 hi
        refine le_trans (card_le_card ?_) (hmax (a, i) (mem_offDiag.2 ⟨h_filter_subset_2 ha, h_filter_subset_2 hi'.1, hi'.2.1.symm⟩))
        intro j hj
        obtain ⟨hj, he⟩ := mem_filter.1 hj
        have hj' := mem_filter.1 hj
        have wi : 0 < w (s i - s a) := FinitePlace.pos_iff.2 (kernel_nonzero i hi)
        refine mem_filter.2 ⟨h_filter_subset_2 hj'.1, ?_⟩
        simp only [map_sub]
        rw [(main_composite_result_height_bounds L w _ _ 0).2.2.2.2 (by rw [map_div₀, he, div_self wi.ne']), ← sub_div, map_div₀, div_lt_one wi,
          not_lt, ← he, show s j - s a - (f j - s a) = -(f j - s j) by ring, map_neg_eq_map]
        exact hj'.2.2)
    refine this.trans ?_
    gcongr
    exact (filter_subset _ _).trans h_filter_subset_2
  have homogeneous_independent_count_bound : ((Y₁ ×ˢ Y₁).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card = ∑ a ∈ Y₁, (I a).card := by
    simp only [card_filter, I]
    rw [sum_product_right]
  have card_sq_bound : (Y.card : ℝ) ^ 2 ≤ 64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ) := by
    have : Y.card ^ 2 ≤ 64 * c * ∑ a ∈ Y₁, (I a).card := by rw [← homogeneous_independent_count_bound]; convert rule_pair_list
    exact_mod_cast this
  calc (Y.card : ℝ) ^ 2 * l ≤ (64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ)) * l := by gcongr
    _ = 64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ) * l := by rw [mul_assoc, sum_mul]
    _ ≤ 64 * c * ∑ a ∈ Y, ((2 * M + 1) * nu q * l + D / M * ∑ x ∈ Y, |Real.log (w (s x - s a))|) := by
      refine mul_le_mul_of_nonneg_left ((sum_le_sum loc).trans ?_) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg h_filter_subset_2 fun _ _ _ => by positivity
    _ = _ := by
      rw [sum_add_distrib, sum_const, ← mul_sum, sum_comm, nsmul_eq_mul]
      simp only [nu]
      ring

end height_comparison_framework.valuation_compatible_data
