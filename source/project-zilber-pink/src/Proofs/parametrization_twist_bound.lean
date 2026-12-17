import Proofs.parametrized_independent_family
import Proofs.analytic_relation_lift
import Proofs.complex_matrix_norm

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus

theorem main_hypothesis_parametrization_implies_twist_bound (property_C_monotone : twist_bound_statement) : main_hypothesis_parametrization := fun s ζ R a n q m f G G' T κ hR hm hN hA hM hS hκ hΓ => by
  have h := injective_implies_property_13 (a := a) id Function.injective_id
  have r : 16 ≤ R := le_trans (by norm_num) hR
  have ha := hM.dim.1
  have hB : 16 * R ≤ A 3 R := by
    have h1 := a_le_t_minus_invR_times_J_with_Q ((zero_count_main.A.number_field_extension_bound_main.2.2 0 0 R 0).2.2 r)
    have h2 : A 1 R ≤ A 3 R := ack_mono_right 6 ((lt_ack_right 6 R).trans (lt_ack_right 6 _)).le
    refine le_trans ?_ (h1.trans h2)
    rw [pow_succ]
    exact Nat.mul_le_mul_right R (r.trans (Nat.le_self_pow (by norm_num) R))
  have cd : Fintype.card (Fin a ⊕ Fin a) = a + a := by simp
  obtain ⟨L, -, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound, le_H_plus_one_times_pi⟩ := index_type_constructor approximation_growth_bounds.smooth_fiber_analysis.list_extension_degree_bound_statement approximation_growth_bounds.smooth_fiber_analysis.main_result_37 approximation_growth_bounds.smooth_fiber_analysis.degree_bound_closure_properties_holds property_C_monotone
    (h.up (fun _ => id) (by omega) (approximation_growth_bounds.analysis_matrix_tools.monotonicity_of_relation_in_D h.partial_in_weierstrass (by omega)))
    (approximation_growth_bounds.smooth_fiber_analysis.main_conjecture_holds_smooth_fiber_analysis _ _ (A 3 R) (by omega) (by rw [length_of_e_sequence, cd]; omega)
      (((zero_count_main.A.number_field_extension_bound_main.1 _ _ _ 0).2.2.2.2.2.2.1 (e_sequence_smoothness id).1).2.1 _ (by omega))) le_rfl hR hm hN hA hM hS hκ hΓ
  obtain ⟨K, hK⟩ := approximation_growth_bounds.smooth_fiber_analysis.closure_membership_transfer_holds _ L 14 _ (by omega) (by norm_num) choice_q_H_pi_bound (property_monotone_in_cardinality m_divisible_by_three (by norm_num))
  exact ⟨_, inferInstance, inferInstance, L, K, ev_z_eval_one id, by omega, hK, h.analytic.continuous, identity_map_injective, h.t_is_divisible_by_p,
    fun i => i.rec choice_cp_log_q_bound fun p => le_H_plus_one_times_pi p.1 p.2⟩

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus
