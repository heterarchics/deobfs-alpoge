import Proofs.bounded_integral_coefficients
import Proofs.homogeneous_poly_finiteness

theorem derivation_frame_existence.main_finiteness_chain : derivation_frame_existence.height_bound_theorem → derivation_frame_existence.computable_enumeration_number_fields := by
  intro h n d d3 K _ _ S
  obtain ⟨c, h⟩ := h n d (Module.finrank ℚ K) d3
  exact ⟨(derivation_frame_existence.pair_factorization_definitions.fin (derivation_frame_existence.pair_factorization_definitions.nilpotent_ideal_membership _)).toFinset, fun F f r => (h K rfl S F f r).imp fun a => .imp fun g u => (Set.Finite.mem_toFinset _).2 ⟨derivation_frame_existence.pair_factorization_definitions.hom f a g.val, u⟩⟩
