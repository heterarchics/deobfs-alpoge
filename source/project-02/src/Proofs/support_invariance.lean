import Proofs.integral_closure_kernel

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_approximation_integral_closure

theorem property_implies_support_invariance (h : has_property_valuation_ring_axioms_3) : integral_data := by
  intro K L _ _ _ _ _ _ W hW f m Q ν b hb hr hN
  have := good_valuation_subring_intro L h hW
  obtain ⟨z, a, G, p, c⟩ := exists_extended_kernel_data ν hb hr hN
  exact ⟨⟨f, z, G, p, none⟩, rfl, ⟨c.mem, c.integral_closure_in_localization, fun _ e => subset_U ν.tr (valuation_subring_from_ball b) (c.ring_b_le_R ν.tr e)⟩,
    c.eqn.monic, c.eqn.degree, (c.eqn.ker G).2 dvd_rfl, c.eqn.top,
    fun i j => ⟨mem_subring_polynomial_lift_iff.1 c.eqn.mem i j, mem_subring_polynomial_lift_iff.1 c.hmem i j⟩, c.map_ne_x⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
