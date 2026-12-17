import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

private theorem valuation_eventually_max {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hR : integral_valuation_structure L t) (b : ring_hom_data L t) {c : Ω}
    (hc : c ≠ 0) (ξ : Ω) : ∀ᶠ l in Filter.cofinite, b.1 (algebraMap L Ω l * c - ξ) = max (b.1 c) (b.1 ξ) := by
  rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
  · obtain ⟨l₀, h₀⟩ := hR.residue b (ξ / c) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
    filter_upwards [Filter.eventually_cofinite_ne l₀] with l hl
    have e : algebraMap L Ω l * c - ξ = c * (algebraMap L Ω (l - l₀) - (ξ / c - algebraMap L Ω l₀)) := by
      rw [map_sub]
      field_simp
      ring
    have h1 := b.b_algebraMap_ne_zero (sub_ne_zero.2 hl)
    rw [e, map_mul, Valuation.map_sub_eq_of_lt_left _ (h₀.trans_eq h1.symm), h1, mul_one, max_eq_left h]
  · refine Filter.Eventually.of_forall fun l => ?_
    rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.b_algebraMap_le_one l)).trans_lt h

theorem main_result_165 : prop_l_implication := by
  intro G h_cond_3 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.def_X
  have := hB.valuation_field_infinite
  have ex : ∀ l : L, ∃ x, l ≠ 0 → M.Over x β ∧ x.val (M.par β) = algebraMap L Ω l * c := fun l => by
    by_cases hl : l = 0
    · exact ⟨(cl.infinitely_many_valuations_2 Ω F).nonempty.some, fun h => absurd hl h⟩
    · obtain ⟨x, hx, -⟩ := (h_cond_3 L Ω F t hB X b S M hM β).2.1 (algebraMap L Ω l * c) (by
        unfold reduction_problem_data.approx_condition_D
        rwa [map_mul, b.b_algebraMap_ne_zero hl, one_mul])
      exact ⟨x, fun _ => hx⟩
  choose P hP using ex
  refine ⟨P, hP, fun a ha => ?_⟩
  let good_function_structure_probabilistic_independence_bounds : F → Prop := fun a => a ≠ 0 ∧ ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).to_fin_conversion a = 0 ∧ b.1 ((P l).val a) = s
  have mk : ∀ a s, s ≠ 0 → (∀ᶠ l in Filter.cofinite, (P l).upper_tail_sup 0 a ∧ b.1 ((P l).val a) = s) → good_function_structure_probabilistic_independence_bounds a := by
    intro a s hs h
    have ha : a ≠ 0 := by
      rintro rfl
      obtain ⟨l, h1, h2⟩ := h.exists
      rw [((P l).val_eq_zero_iff_nonunit cl h1).2 (Or.inl rfl), map_zero] at h2
      exact hs h2.symm
    exact ⟨ha, s, hs, h.mono fun l h =>
      ⟨((P l).val_ne_zero_iff_unit_valuation_arithmetic_laurent_series cl ha h.1).1 fun h0 => hs (by simpa [h0] using h.2.symm),
      h.2⟩⟩
  have mul : ∀ a a', good_function_structure_probabilistic_independence_bounds a → good_function_structure_probabilistic_independence_bounds a' → good_function_structure_probabilistic_independence_bounds (a * a') := by
    rintro a a' ⟨ha, s, hs, h⟩ ⟨ha', s', hs', h'⟩
    refine ⟨mul_ne_zero ha ha', s * s', mul_ne_zero hs hs', ?_⟩
    filter_upwards [h, h'] with l h h'
    rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ ha ha', (P l).valuation_val_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx (Or.inr h.1.ge)
      (Or.inr h'.1.ge), map_mul, h.1, h'.1, h.2, h'.2]
    exact ⟨rfl, rfl⟩
  have pow : ∀ a (n : ℤ), good_function_structure_probabilistic_independence_bounds a → good_function_structure_probabilistic_independence_bounds (a ^ n) := by
    rintro a n ⟨ha, s, hs, h⟩
    refine ⟨zpow_ne_zero _ ha, s ^ n, zpow_ne_zero _ hs, h.mono fun l h => ?_⟩
    rw [(P l).valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio ha, (P l).valuation_of_power_valuation_power_properties cl ha h.1, map_zpow₀, h.1, h.2]
    exact ⟨mul_zero _, rfl⟩
  have const : ∀ e : Ω, e ≠ 0 → good_function_structure_probabilistic_independence_bounds (algebraMap Ω F e) := fun e he => mk _ (b.1 e) (by simpa using he)
    (.of_forall fun l => ⟨(P l).zero_algebraMap cl.trivial_on_base e,
      by rw [(P l).val_algebraMap_eq_id cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx]⟩)
  have line : ∀ ξ, good_function_structure_probabilistic_independence_bounds (M.par β - algebraMap Ω F ξ) := fun ξ => mk _ (max (b.1 c) (b.1 ξ)) (by simp [hc]) (by
    filter_upwards [valuation_eventually_max (G.combined_axioms.mean L Ω t hB) b hc ξ, Filter.eventually_cofinite_ne 0] with l h hl
    have h1 := (hM.par β).1.1 _ (hP l hl).1
    have h2 := (P l).zero_algebraMap cl.trivial_on_base ξ
    rw [(P l).val_subtraction cl h1 h2, (hP l hl).2, (P l).val_algebraMap_eq_id cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx]
    exact ⟨(P l).val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation h1 h2, h⟩)
  obtain ⟨e, k, m, u, he, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  rw [Algebra.smul_def]
  refine (mul _ _ (const e he) (mul _ _ (mul _ _ (pow _ _ (by simpa using line 0))
    (Finset.prod_induction _ good_function_structure_probabilistic_independence_bounds mul (by simpa using const 1 one_ne_zero) fun ξ _ => pow _ _ (line ξ)))
    ⟨hu.map_ne_zero_2, 1, one_ne_zero, ?_⟩)).2
  filter_upwards [Filter.eventually_cofinite_ne 0] with l hl
  exact (hu.1 _ (hP l hl).1).imp_right (valuation_one_near_one.valuation_one_near_one_implies_val_one _)

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
