import Proofs.exponential_bound_height_chain

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework bounded_height_framework.E.hydra_growth_complexity_bounds

namespace triple_bound_lower

theorem triple_bound_lower_bound_20 (q t : ℕ) :
    witt_approximation_core.shifted_composite_expr q ≤ transformed_function_qt q t ∧ q_t_bound q t ≤ transformed_function_qt q t ∧ 20 ≤ transformed_function_qt q t := by
  have hs : witt_approximation_core.shifted_composite_expr q = 7 * q + 40 := by
    simp only [witt_approximation_core.shifted_composite_expr, witt_approximation_core.composite_expr_plus_2linear, witt_approximation_core.offset_q_plus_four, witt_approximation_core.linear_expr_3q_plus_16]; ring
  have hl : transformed_function_qt q t = 6 * (t + 1) * (q + 1) * (witt_approximation_core.shifted_composite_expr q + 1) := rfl
  rw [hl, q_t_bound, hs]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (q * t), Nat.zero_le t, Nat.zero_le q]

end triple_bound_lower

theorem step_one_height_bound_height_bound_chain_2 : triple_bound_lower := by
  intro d q t _ hm hκ
  obtain ⟨group_action_jet_smoothness, lead_neq_r, h_log_two_nonneg_3⟩ := triple_bound_lower.triple_bound_lower_bound_20 q t
  have e : helper_triple_composition d q t = global_bound_constant d q (q_t_bound q t) (witt_approximation_core.shifted_composite_expr q) (transformed_function_qt q t) (iterated_function_qt q t)
      (helper_composition_qt q t) := rfl
  have eval_mv_poly_map : sum_d_q_helper d q t = d + q + transformed_function_qt q t := rfl
  rw [e]
  generalize sum_d_q_helper d q t = y at hm hκ eval_mv_poly_map ⊢
  generalize helper_composition_qt q t = κ at hκ ⊢
  generalize iterated_function_qt q t = m at hm ⊢
  generalize transformed_function_qt q t = l at group_action_jet_smoothness lead_neq_r h_log_two_nonneg_3 eval_mv_poly_map ⊢
  generalize q_t_bound q t = r at lead_neq_r ⊢
  generalize witt_approximation_core.shifted_composite_expr q = s at group_action_jet_smoothness ⊢
  have hy : 20 ≤ y := by omega
  have n₀ := @tower_bound_large_y 0 y hy
  have n := @tower_bound_large_y 1 y hy
  have Y : equiv_structure 0 y 0 y := tower_bound_of_single_exp Nat.lt_two_pow_self.le
  have L : equiv_structure 0 y 0 l := Y.weight_dominate (by omega)
  have D : equiv_structure 0 y 0 d := Y.weight_dominate (by omega)
  have Q : equiv_structure 0 y 0 q := Y.weight_dominate (by omega)
  have S : equiv_structure 0 y 0 s := Y.weight_dominate (by omega)
  have R : equiv_structure 0 y 0 r := Y.weight_dominate (by omega)
  have M : equiv_structure 0 y 6 m := tower_bound_of_single_exp (by omega)
  have gram_determinant_properties := M.add (n₀ 1)
  have T := (n₀ 8).mul (gram_determinant_properties.pow 2)
  have K' := ((n₀ 4).mul Q).mul gram_determinant_properties
  have C := gram_determinant_properties.mul (((n₀ 2).mul T).mul (L.add S))
  have G : equiv_structure 0 y 14 (bound_s_l_m_alt s l m) :=
    ((T.mul L).weight_dominate (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).mono (by decide)
  have A : equiv_structure 0 y 16 (bound_q_s_l_m q s l m) := (K'.mul G).mono (by decide)
  have E : equiv_structure 1 y 42 (bound_q_s_l_m q s l m + κ + 1) := by
    have E' : equiv_structure 1 y 42 (bound_q_s_l_m q s l m + (κ + 1)) := (A.up.add hκ).mono (by decide)
    rwa [← add_assoc] at E'
  have P : equiv_structure 1 y 44 (power_sum_coefficient_sequence d q s l m κ (d + 1)) :=
    ((((n 8).mul D.up).pow_step (D.add (n₀ 1))).mul E).mono (by decide)
  have Z : equiv_structure 0 y 22 (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m) := ((K'.add C).add A).mono (by decide)
  have F := ((((n 100).mul D.up).mul Q.up).mul (R.up.pow 4)).mul (Z.up.add P)
  exact F.mono (by decide)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
