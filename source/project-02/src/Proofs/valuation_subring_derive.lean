import Proofs.adic_subring_integral

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing adic_subring_valuation

theorem derive_property_implies_valuation_subring_associated_set (h : derive_property_axiom) : valuation_subring_associated_set := by
  intro K L _ _ _ _ _ _ W hW f hf U hU
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, ci, -, -, -, -, cl, -⟩ := h.closure K L W hW f hf
  refine ⟨?_, inv_f_eq, subset_U hU, fun _ => valuation_ring_unit_inverse, fun _ => integral_element_in_valuation_ring_adic_subring_valuation, fun m => ?_, fun m x hx => ?_,
    fun U' hU' => valuation_ring_equality_criterion hU hU', fun f' _ h' => ?_⟩
  · rintro φ (rfl | rfl) hφ x
    · exact (mem_iff_exists_s hφ).trans (exists_congr fun _ => and_assoc)
    · rw [← inv_f_eq]
      exact (mem_iff_exists_s hφ).trans (exists_congr fun _ => and_assoc)
  · refine le_antisymm (subset_U hU) fun x hx => (mem_iff_exists_s m.1).2 ?_
    exact (cl ⟨U, hU, f, m⟩ m x hx).imp fun _ => and_assoc.2
  · refine approximation_by hU (subset_U hU hx) fun interleave_sequences_transcendental_element_existence => ?_
    obtain ⟨V, rfl⟩ : ∃ V : lifted_valuation L W, V.V = U := ⟨⟨U, hU, x, interleave_sequences_transcendental_element_existence⟩, rfl⟩
    obtain ⟨_, -, mt, -⟩ := hV V
    obtain ⟨φ, hφ, e', e⟩ := indicator_one W V.V f
    have h_not_row_op_closed : ¬ row_op_closed_property K V.V φ := by
      rcases e' with rfl | rfl
      · exact m
      · exact fun c => m (show V ∈ relevant_valuations_set W f from ci ▸ c)
    obtain ⟨a, ha⟩ := not_not.1 (transcendental_iff_not_in_range.not.1 ((mt φ).not.1 h_not_row_op_closed))
    have alg : ∀ y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ, IsAlgebraic (ResidueField W) (V.subgroup_map y) := fun y hy => by
      by_contra c
      obtain ⟨P, hP⟩ := torsion_point_exponential c
      obtain ⟨index_map_fin2_to_fin7, hr⟩ := hb ⟨V, P⟩
      exact hP ((hr y).2.1.1 (adic_subring_le_valuation_ring index_map_fin2_to_fin7 ((hr φ).2.1.2 ⟨hφ, ha ▸ valuation_unit_bound_valuation_derivation_degree P a⟩) hy)).2
    obtain ⟨s, hs, hs'⟩ := (mem_iff_exists_s hφ).1 (e _ ▸ hx)
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    refine (mt x).1 interleave_sequences_transcendental_element_existence ?_
    rw [← mul_div_cancel_left₀ x s0, V.red_div (adic_subring_le_valuation_ring hU hφ hs') hs.2, div_eq_mul_inv]
    exact (alg _ hs').mul (alg _ hs.1).inv
  · have le : center_subring W f' U ≤ center_subring W f U := h'.elim (valuation_ring_monotone_in_element hU) fun c => inv_f_eq.ge.trans (valuation_ring_monotone_in_element hU c)
    exact ⟨le, fun U' hU' e => (valuation_ring_equality_criterion hU hU').2 fun x hx => (valuation_ring_equality_criterion hU hU').1 e x (le hx)⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
