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

theorem prop_m_implication_valuation_implication_chain_3_2 : prop_m_implication_valuation_implication_chain_3_3 := by
  intro G _ hF hV hC L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.def_X
  have := hB.valuation_field_infinite
  obtain ⟨P, hP, h⟩ := hC L Ω F t hB X b S M hM β c hc hmid
  have pi_coding : ∀ l e, (P l).val (algebraMap Ω F e) = e := fun l e =>
    (P l).val_algebraMap_eq_id cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx e
  have ex : ∀ a, ∃ s, ∀ᶠ l in Filter.cofinite, (P l).upper_tail_sup 0 a ∧ b.1 ((P l).val a) = s := fun a => by
    by_cases ha : a = 0
    · exact ⟨0, .of_forall fun l => ⟨Or.inl ha, by rw [ha, ← map_zero (algebraMap Ω F), pi_coding, map_zero]⟩⟩
    · obtain ⟨s, -, hs⟩ := h a ha
      exact ⟨s, hs.mono fun l h => ⟨Or.inr h.1.ge, h.2⟩⟩
  choose μ hμ using ex
  have const : ∀ e, μ (algebraMap Ω F e) = b.1 e := fun e => by
    obtain ⟨l, -, h⟩ := (hμ (algebraMap Ω F e)).exists
    rw [← h, pi_coding]
  let m : Valuation F ℝ≥0 :=
    { toFun := μ
      map_zero' := by simpa using const 0
      map_one' := by simpa using const 1
      map_mul' := fun a a' => by
        obtain ⟨l, h1, h2, h3⟩ := ((hμ a).and ((hμ a').and (hμ (a * a')))).exists
        rw [← h1.2, ← h2.2, ← h3.2, (P l).valuation_val_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx h1.1 h2.1, map_mul]
      map_add_le_max' := fun a a' => by
        obtain ⟨l, h1, h2, h3⟩ := ((hμ a).and ((hμ a').and (hμ (a + a')))).exists
        change μ (a + a') ≤ max (μ a) (μ a')
        rw [← h1.2, ← h2.2, ← h3.2, (P l).val_add_height_bound_valuation_framework cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx h1.1 h2.1]
        exact Valuation.map_add _ _ _ }
  have hm : M.par_valuation_condition b.1 β c m := by
    refine ⟨fun e => ⟨const e, ?_⟩, fun a ha => ?_⟩
    · obtain ⟨l, h1, h2, hl⟩ := ((hμ (M.par β / algebraMap Ω F c - algebraMap Ω F e)).and
        ((valuation_eventually_max (G.combined_axioms.mean L Ω t hB) b one_ne_zero e).and (Filter.eventually_cofinite_ne 0))).exists
      have h3 := (hM.par β).1.1 _ (hP l hl).1
      have h4 : algebraMap Ω F c ≠ 0 := by simpa using hc
      have h5 := cl.trivial_on_base Ω F (P l) c hc
      have reduction_coordinate_height_dichotomy : (P l).upper_tail_sup 0 (M.par β / algebraMap Ω F c) := by
        simpa [div_eq_mul_inv] using (P l).field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h3 ((P l).integral_inv_of_unit_residue cl h4 h5)
      change μ _ = _
      rw [← h1.2, (P l).val_subtraction cl reduction_coordinate_height_dichotomy ((P l).zero_algebraMap cl.trivial_on_base e), (P l).embedding_commutes_with_rational_function cl h3 h4 h5, (hP l hl).2, pi_coding, pi_coding,
        mul_div_cancel_right₀ _ hc]
      simpa using h2
    · obtain ⟨l, h1, hl⟩ := ((hμ a).and (Filter.eventually_cofinite_ne 0)).exists
      have h2 := ((hV L Ω F t hB X b S M hM β).2 a ha).2 _ (hP l hl).1
      change μ a ≤ 1
      rw [← h1.2, ← sub_add_cancel ((P l).val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
      exact Valuation.map_add_le _ h2.le (b.b_algebraMap_le_one _)
  refine ⟨m, hm, fun c' m' hc' hm' => Valuation.ext fun a => ?_⟩
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
  have hc0 : c' ≠ 0 := fun h => hc (by simpa [h] using hc'.symm)
  have line : ∀ ξ, m' (M.par β - algebraMap Ω F ξ) = m (M.par β - algebraMap Ω F ξ) := fun ξ => by
    rw [hm.1.val_quotient_sub_eq_max hc, hm'.1.val_quotient_sub_eq_max hc0, hc']
  have par : m' (M.par β) = m (M.par β) := by simpa using line 0
  obtain ⟨e, k, n, u, -, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  simp only [hm.1.val_smul_eq_b_mul, hm'.1.val_smul_eq_b_mul, map_mul, Finsupp.prod, map_prod, map_zpow₀, line, par,
    hu.one_val_eq_one cl m hm.2, hu.one_val_eq_one cl m' hm'.2]

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
