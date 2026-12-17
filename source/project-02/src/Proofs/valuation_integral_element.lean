import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace valuation_implies_algebraic_main

theorem integral_element_membership_integral_element_basic_properties {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} {ω} {f : K}
    {O : ValuationSubring K} (h : integral_element_tensor_product (L := L) (p := p) O (line_chart 0 ω f)) : f ∈ O := by
  obtain ⟨t, c, y, hc, he⟩ := h
  have coroot_commutes_with_other_e := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) he
  simp only [line_chart, map_sum, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul,
    mul_one, Fin.prod_univ_zero, div_one] at coroot_commutes_with_other_e
  rw [coroot_commutes_with_other_e]
  exact sum_mem fun a _ => hc a

theorem integral_implies_algebraic_integral_element_basic_properties {L K : Type} [Field L] [Field K] [Algebra L K]
    (R : Subring K) (hR : R ≤ (algebraMap L K).range) {f : K} (hf : IsIntegral R f) :
    IsAlgebraic L f := by
  let e : L ≃+* (algebraMap L K).range := RingEquiv.ofBijective (algebraMap L K).rangeRestrict
    ⟨fun a b hab => (algebraMap L K).injective (congrArg Subtype.val hab),
      (algebraMap L K).rangeRestrict_surjective⟩
  have hcomp : (algebraMap L K).comp (e.symm.toRingHom.comp (Subring.inclusion hR)) =
      (RingHom.id K).comp (algebraMap R K) := by
    ext x
    have := congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hR x))
    exact this
  exact (IsIntegral.map_of_comp_eq _ _ hcomp hf).isAlgebraic

end valuation_implies_algebraic_main

theorem valuation_implies_algebraic_main : valuation_wronskian_and_bounds := by
  intro L K _ _ _ p ω f h
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K //
      ((algebraMap L K).range : Set K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact valuation_implies_algebraic_main.integral_element_membership_integral_element_basic_properties (h V fun a => hV ⟨a, rfl⟩)
  rw [iInf_valuationSubring_superset] at hmem
  exact valuation_implies_algebraic_main.integral_implies_algebraic_integral_element_basic_properties _ (Subring.closure_le.2 le_rfl) hmem

end bounded_height_framework.schanuel_main
