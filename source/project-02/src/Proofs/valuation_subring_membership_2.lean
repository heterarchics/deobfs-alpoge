import Proofs.integral_closure_evaluation

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing adic_subring_valuation valuation_subring_ideal_avoidance integral_closure_evaluation_homomorphism

theorem level_eleven_implies_valuation_subring_membership (h : level_eleven_axiom_instance) : valuation_subring_membership_valuation_ring_axioms := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m x
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, tendsto_phi, h_not_row_op_closed, e_map_i_idempotent, el⟩ := transcendental_element_replacement hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [tower_solution.center_subring, e_map_i_idempotent, el]
  intro hb hQ
  obtain ⟨fin, -, -, top, cl, -, -, fr, -⟩ := h.closure K L W hW φ tendsto_phi
  obtain ⟨-, -, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h.efficient_chart_covering K L W hW φ tendsto_phi U hU h_not_row_op_closed
  obtain ⟨s, eta_to_fourth, hs⟩ := clear (W := W) (x := x) hφ top fun Q le => hQ Q (pow_four_le_two_pow Q le)
  have hB : ∀ V ∈ relevant_valuations_set W φ, integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ V.V.toSubring := fun V range_e_mulvec_iff_fixed => adic_subring_le_valuation_ring V.above range_e_mulvec_iff_fixed.1
  obtain ⟨t, tsum_power_series, ht⟩ := derivation_common_divisor (den W U φ) fin.toFinset (fun V => V.V.toSubring) (fun _ => x)
    (fun V range_e_mulvec_iff_fixed s hs => hB V (fin.mem_toFinset.1 range_e_mulvec_iff_fixed) hs.1) fun V range_e_mulvec_iff_fixed => by
      have range_e_mulvec_iff_fixed := fin.mem_toFinset.1 range_e_mulvec_iff_fixed
      obtain ⟨T, image_in_domain, le, hT⟩ := factor_through_kernel h.finite_cover_val_subring hU hφ V range_e_mulvec_iff_fixed
        (val_ev_dominated_by_const V range_e_mulvec_iff_fixed.1 tendsto_phi (hV V).2.1 fun p => (((hV V).2.2.2 φ range_e_mulvec_iff_fixed).2 p).1)
      obtain ⟨P, hP⟩ := two_pow_le_ack_three T image_in_domain le
      obtain ⟨t, a, b, c⟩ := fr T image_in_domain x (hb ⟨T, P⟩ image_in_domain hP)
      obtain ⟨r, multiply_by_function_linear_map, hr⟩ := hT t ⟨a, b⟩
      refine ⟨r, multiply_by_function_linear_map, (V.V.valuation_le_one_iff _).1 (le_trans ?_ ((V.V.valuation_le_one_iff _).2 (hB V range_e_mulvec_iff_fixed c)))⟩
      rw [map_mul, map_mul]
      exact mul_le_mul_left hr _
  refine (mem_iff_exists_s hφ).2 ⟨s * t, mul_mem eta_to_fourth tsum_power_series, (cl _).2 ⟨?_, fun V range_e_mulvec_iff_fixed => ?_⟩⟩
  · rw [mul_right_comm]; exact mul_mem hs (subring_inclusion_monotonicity le_top tsum_power_series.1)
  · rw [mul_assoc]; exact mul_mem (hB V range_e_mulvec_iff_fixed eta_to_fourth.1) (ht V (fin.mem_toFinset.2 range_e_mulvec_iff_fixed))

end bounded_height_framework.filter_structure_shift_lift_convexity
