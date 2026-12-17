import Proofs.valuation_derivation_data

namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open valuation_derivation_degree.V
open scoped Classical

theorem opaque_implication_ultraproduct_valuation_hierarchy_2 (h : condition_level_4_ultraproduct_valuation_hierarchy) : valuation_membership_via_transcendence := by
  intro K L _ _ _ _ _ _ W hW U s F hU hs ⟨x₀, hx₀, h_exists_11⟩ hO hV
  obtain ⟨f, fin_measurable, hc, hl⟩ := h.join K L W hW (s.filter (Transcendental K)) ⟨x₀, Finset.mem_filter.2 ⟨hx₀, h_exists_11⟩⟩
    fun x hx => (Finset.mem_filter.1 hx).2
  have comp : ∀ V ∈ relevant_valuations_set W f, (∀ x ∈ s, x ∈ V.V) → F ∈ V.V := fun V m H => by
    rw [hc] at m
    obtain ⟨x, hx, m⟩ := Set.mem_iUnion₂.1 m
    exact hV V H x (Finset.mem_filter.1 hx).1 m
  by_cases mv : row_op_closed_property K U f
  · exact comp ⟨U, hU, f, mv⟩ mv hs
  obtain ⟨-, -, -, hb, hQ⟩ := h.basic K L W hW
  have lw := h.valuation_subring_set K L W hW f fin_measurable
  have mem : ∀ U' : ValuationSubring L, weighted_homogeneous_support_condition W U' → center_subring W f U' = center_subring W f U → ∀ x ∈ s, x ∈ U' := by
    intro U' hU' e x hx
    by_cases commutator_defect_with_ab : Transcendental K x
    · refine (lw U' hU').2.2.1 (e ▸ ?_)
      obtain m | m := hl U hU x (Finset.mem_filter.2 ⟨hx, commutator_defect_with_ab⟩)
      · exact m
      · have x0 : x ≠ 0 := fun z => commutator_defect_with_ab (z ▸ isAlgebraic_zero)
        have v1 := (U.valuation_le_one_iff _).2 ((lw U hU).2.2.1 m)
        have v2 := (U.valuation_le_one_iff _).2 (hs x hx)
        have := (lw U hU).2.2.2.1 _ m (le_antisymm v1 (by
          rw [map_inv₀]; exact (one_le_inv₀ ((Valuation.pos_iff _).2 x0)).2 v2))
        rwa [inv_inv] at this
    · obtain ⟨a, rfl⟩ : ∃ a, algebraMap K L a = x := by
        by_contra c
        exact commutator_defect_with_ab (algebraically_closed_transcendental (not_exists.1 c))
      exact (hU' a).2 ((hU a).1 (hs _ hx))
  refine (lw U hU).2.2.1 (h.locality K L W hW f fin_measurable U hU mv F (fun b m e => ?_) fun Q e => ?_)
  · exact comp b.1 m fun x hx => (((hb b).2 x).2.1.1 (mem _ (hb b).1 e x hx)).1
  · exact hO Q.1.valuationSubring (fun c => valuation_unit_bound_valuation_derivation_degree Q c) fun x hx => (((hQ Q).2 x).2.1.1 (mem _ (hQ Q).1 e x hx)).1

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
