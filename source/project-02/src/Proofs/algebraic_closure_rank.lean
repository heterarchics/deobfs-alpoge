import Proofs.integral_closure_finiteness
import Proofs.integral_level_set_membership

noncomputable section

open Module Filter IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace bounded_height_framework.height_bound_conjectures_2.Field

theorem algebraic_closure_rank_condition_valuation_ring_integral_closure : frame_element_transcendence := by
  intro k K _ _ _ _ φ hφ hfin
  have := adjoin_transcendental_is_pir_valuation_ring_integral_closure hφ
  have hR := integral_closure_finite_adjoin_transcendental hφ
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k {φ}) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := k⟮φ⟯)).2 inferInstance
  refine ⟨hR, ?_, fun f => ?_, membership_integral_and_invertible_char φ, fun f hf => integral_eventually_in_level_set ?_ hf⟩
  · have := IsNoetherianRing.of_finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)
    have := Ring.DimensionLEOne.integralClosure (Algebra.adjoin k {φ}) K
    have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Algebra.adjoin k {φ}) k⟮φ⟯ (L := K)
    exact {}
  · obtain ⟨c, hc, h⟩ := (halg.isAlgebraic f).exists_integral_multiple
    exact ⟨c, c.2, by simpa using hc, h⟩
  · rintro rfl
    exact hφ isAlgebraic_zero

end bounded_height_framework.height_bound_conjectures_2.Field
