module
public import Proofs.linear_form_iteration
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
namespace polynomial_encoding_degree
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem height_one_set {G G' : ℕ → ℕ} (h : level_relation 1 G G') (g : ℕ) :
    g ≤ G g ∧ G (G g) ≤ bound_s_l_m G g ∧ 1 ≤ bound_s_l_m G g ∧ g ≤ iterated_power G g * g + bound_s_l_m G g ∧
      G (G g) ≤ iterated_power G g * g + bound_s_l_m G g ∧ iterated_power G g * g + bound_s_l_m G g ≤ auxiliary_index_computation G g ∧
      auxiliary_index_computation G g ≤ iterated_g_twice G g ∧ iterated_power G g ≤ iterated_g_via_another G g ∧ 2 * iterated_g_twice G g ≤ iterated_g_via_another G g ∧
      G (G g) ≤ iterated_g_via_another G g ∧ iterated_g_power_expression G g ≤ G' g ∧ 2 * iterated_g_via_another G g ≤ G' g ∧
      (iterated_power G g + 1) ^ g * (2 * iterated_g_via_another G g + 1) ^ g + 1 ≤ G' g := by
  have hG := h.1
  have hL : Lift G G' := level_relation.lift (i := 0) h
  have k : 1000 ≤ G^[2] g := hG.thousand_le_double_iterate g
  have c : ∀ {n i : ℕ}, n ≤ 1000 → 2 ≤ i → n ≤ G^[i] g := fun hn hi =>
    (hn.trans k).trans (hG.lift_iterate_monotone hi le_rfl)
  have l1 : g < G g := hG.lower_tail_sup g
  have q_times_H1_times_exp_le_H1_pi : G g < G (G g) := hG.lower_tail_sup _
  have H1_pi_plus_terms_le_exp_T : G (G g) < bound_s_l_m G g := hG.lower_tail_sup _
  have cp_log_q_times_H1_pi_le_q_times : iterated_power G g * g + bound_s_l_m G g < auxiliary_index_computation G g := hG.lower_tail_sup _
  have counting_function_upper_bound_choice_cardinality_bounds : auxiliary_index_computation G g < iterated_g_twice G g := hG.lower_tail_sup _
  have height_plus_one_le_two_pow_bit : 2 * iterated_g_twice G g + 1 ≤ (2 * iterated_g_twice G g + 1) ^ (iterated_g_twice G g + 1) :=
    Nat.le_self_pow (by omega) _
  have bit_length_le_threshold : (2 * iterated_g_twice G g + 1) ^ (iterated_g_twice G g + 1) < iterated_g_via_another G g := by
    unfold iterated_g_via_another aux_t_expression
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (hG.lower_tail_sup _)
  have not_dvd_eight : iterated_power G g ≤ iterated_power G g * g + bound_s_l_m G g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [iterated_power, pow_zero, mul_zero, zero_add]
      omega
    · have := Nat.le_mul_of_pos_right (iterated_power G g) hg
      omega
  have d3 : bound_s_l_m G g ≤ G^[3] g := le_rfl
  have main_theorem_chain_3_main_implication_chains : iterated_power G g ≤ G^[4] g := hG.two_pow_q_le_C d3 (hG.le_iterate_self 3 g)
  have hypotheses_implication_chain : iterated_power G g * g ≤ G^[5] g := hG.entropy_subadditive main_theorem_chain_3_main_implication_chains (hG.le_iterate_self 4 g)
  have e6_weight_finset : iterated_power G g * g + bound_s_l_m G g ≤ G^[6] g := hG.c_plus_8_le_C hypotheses_implication_chain (hG.up d3 (by norm_num))
  have G_property_7 : auxiliary_index_computation G g ≤ G^[7] g := hG.iterate_bound_apply_g e6_weight_finset
  have chart_existence : iterated_g_twice G g ≤ G^[8] g := hG.iterate_bound_apply_g G_property_7
  have a_9_le_g_r : 2 * iterated_g_twice G g ≤ G^[9] g := hG.entropy_subadditive (c (n := 2) (i := 8) (by norm_num) (by norm_num)) chart_existence
  have h_ackermann_bound : 2 * iterated_g_twice G g + 1 ≤ G^[10] g := hG.c_plus_8_le_C a_9_le_g_r (c (n := 1) (i := 9) (by norm_num) (by norm_num))
  have nine_le_witness : iterated_g_twice G g + 1 ≤ G^[10] g :=
    hG.up (hG.c_plus_8_le_C chart_existence (c (n := 1) (i := 8) (by norm_num) (by norm_num))) (by norm_num)
  have p11 : (2 * iterated_g_twice G g + 1) ^ (iterated_g_twice G g + 1) ≤ G^[11] g := hG.two_pow_q_le_C h_ackermann_bound nine_le_witness
  have iterated_growth_bound_2 : 2 * (2 * iterated_g_twice G g + 1) ^ (iterated_g_twice G g + 1) ≤ G^[12] g :=
    hG.entropy_subadditive (c (n := 2) (i := 11) (by norm_num) (by norm_num)) p11
  have iterate_bound_11 : 2 * (2 * iterated_g_twice G g + 1) ^ (iterated_g_twice G g + 1) + 2 ≤ G^[13] g :=
    hG.c_plus_8_le_C iterated_growth_bound_2 (c (n := 2) (i := 12) (by norm_num) (by norm_num))
  have h_g_bound_6 : G (2 * (2 * iterated_g_twice G g + 1) ^ (iterated_g_twice G g + 1) + 2) +
      (2 * iterated_g_twice G g + 1) ^ (iterated_g_twice G g + 1) ≤ G^[15] g :=
    hG.c_plus_8_le_C (hG.iterate_bound_apply_g iterate_bound_11) (hG.up p11 (by norm_num))
  have complexity_bound_2 : iterated_g_via_another G g ≤ G^[16] g := hG.iterate_bound_apply_g h_g_bound_6
  have h_complexity_bound : iterated_g_via_another G g + 2 ≤ G^[17] g := hG.c_plus_8_le_C complexity_bound_2 (c (n := 2) (i := 16) (by norm_num) (by norm_num))
  have h_complexity_bound_3 : iterated_g_via_another G g + 4 ≤ G^[17] g := hG.c_plus_8_le_C complexity_bound_2 (c (n := 4) (i := 16) (by norm_num) (by norm_num))
  have complexity_bound : iterated_g_power_expression G g ≤ G^[19] g := hG.iterate_bound_apply_g (hG.two_pow_q_le_C h_complexity_bound h_complexity_bound_3)
  have t_pow_pos : 2 * iterated_g_via_another G g ≤ G^[17] g := hG.entropy_subadditive (c (n := 2) (i := 16) (by norm_num) (by norm_num)) complexity_bound_2
  have h_complexity_bound_4 : 2 * iterated_g_via_another G g + 1 ≤ G^[18] g := hG.c_plus_8_le_C t_pow_pos (c (n := 1) (i := 17) (by norm_num) (by norm_num))
  have cycle_depth_bound : iterated_power G g + 1 ≤ G^[17] g :=
    hG.up (hG.c_plus_8_le_C main_theorem_chain_3_main_implication_chains (c (n := 1) (i := 4) (by norm_num) (by norm_num))) (by norm_num)
  have cycle_depth_pow : (iterated_power G g + 1) ^ g ≤ G^[19] g := hG.up (hG.two_pow_q_le_C cycle_depth_bound (hG.le_iterate_self 17 g)) (by norm_num)
  have pow_growth_bound : (2 * iterated_g_via_another G g + 1) ^ g ≤ G^[19] g := hG.two_pow_q_le_C h_complexity_bound_4 (hG.le_iterate_self 18 g)
  have h_depth_bound_2 : (iterated_power G g + 1) ^ g * (2 * iterated_g_via_another G g + 1) ^ g + 1 ≤ G^[21] g :=
    hG.c_plus_8_le_C (hG.entropy_subadditive cycle_depth_pow pow_growth_bound) (c (n := 1) (i := 20) (by norm_num) (by norm_num))
  refine ⟨l1.le, H1_pi_plus_terms_le_exp_T.le, by omega, by omega, by omega, cp_log_q_times_H1_pi_le_q_times.le, counting_function_upper_bound_choice_cardinality_bounds.le, by omega, by omega, by omega,
    hL.le complexity_bound (by norm_num), hL.le t_pow_pos (by norm_num), hL.le h_depth_bound_2 (by norm_num)⟩

end polynomial_encoding_degree
end valuation_height_bounds_3.derivation_height_main
