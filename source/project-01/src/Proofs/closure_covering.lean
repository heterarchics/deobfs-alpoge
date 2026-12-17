import Proofs.bounded_degree_composition
import Proofs.transcendence_degree_covering
set_option autoImplicit false

theorem transcendence_main_conjectures.reduction_mod_ideal_transfer.closure_implies_covering (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) : transcendence_main_conjectures.target_implies_covering := fun cmp teichm_ller_lift μ h_homogeneous_dynamics => by
  obtain ⟨G, cG, h⟩ := transcendence_main_conjectures.mv_poly_degree_and_algebraic_closure.valuation_and_sum_condition pair_eliminate cmp teichm_ller_lift h_homogeneous_dynamics
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X variable_in_iterated_poly_has_degree_one => ?_⟩
  obtain ⟨𝒵, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := h k σ N l t ht K hK X variable_in_iterated_poly_has_degree_one
  exact ⟨𝒵, term_one_x, total_scale, fun Z m => ⟨(power_p_minus_one_in_closure Z m).1, (power_p_minus_one_in_closure Z m).2.imp fun _ q => ⟨q.2.1, q.1, q.2.2⟩⟩⟩
