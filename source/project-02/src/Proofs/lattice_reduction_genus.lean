import Proofs.ring_property_condition
import Proofs.subalgebra_rank_bound
import Proofs.order_gap_pole_bound
import Proofs.integral_closure_properties

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem main_result_177 : implication_to_discriminant_fiber_algebra_2 := by
  refine fun hL => ⟨fun g C hC => ring_property_from_condition hL hC, fun A γ h => ⟨fun j hj => h.exists_element_with_property_j hj, ?_, ?_, ?_⟩⟩
  · rintro rfl
    exact h.gamma_zero_implies_monogenic
  · intro A' hle δ hδ
    refine ⟨h.subalgebra_rank_bound hle hδ, fun y _ => ?_⟩
    obtain ⟨y', hy', hp⟩ := (h.subalgebra_rank_bound hle hδ).order_gap_yields_pole_bound y
    exact ⟨y', hy', fun n hn => hp n (by push_cast at hn ⊢; omega)⟩
  · obtain ⟨B, hB⟩ := exists_covering_scheme A
    obtain ⟨γ', hγ⟩ := hB.integral_closure_preserves_integral_element h
    exact ⟨B, γ', hB, hB.le, hγ, hB.integrally_closed_from_good_pair, hB.integral_closure_eq_iff_integrally_closed⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
