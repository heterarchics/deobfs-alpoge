module
public import Proofs.cone_integral_sieve_approx

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

set_option maxHeartbeats 800000 in
theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.single_char_sum_approximation {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    |inner_product_form (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) - single_weight_integral_sum sc.n a| ≤ 100 * sc.e * sc.T := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.linear_log_cubic_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_ramification_tower : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  have h_sc_le : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith)
  have one_lt_e : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt valuation_subring_integral.le
  have h_nonzero_action : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_mul_le_26 : 1 ≤ √sc.T := by linarith
  have sqrt_bound_8 : √sc.T ≤ sc.T / 10 := by nlinarith
  have h_log_inverse_eq : Real.log q ≤ sc.T := J.log_q_le_t
  have hH : H X = Real.log q := by rw [uniform_random_variable.H hX, ZMod.card]
  have zmod_two_2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ^ 2 = Real.log q := by rw [norm_sq_W_eq_H hX.1, hH]
  have h_log_le_q : 0 ≤ Real.log q := by rw [← zmod_two_2]; positivity
  have h_poly_coeff_nonneg : 0 ≤ norm_from_origin (J.Y X) := norm_nonneg_normed_cone_structure_3 _
  have hA : norm_from_origin (J.Y X) ≤ 2 * √sc.T := J.ball_bounds w hX
  have omega1_relation : 0 ≤ single_weight_integral_sum sc.n a := by
    unfold single_weight_integral_sum
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_bound_ratio : 4 * sc.e / sc.T ≤ sc.e / 25 := by
    rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; nlinarith
  have hN : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
  obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists _ hN (by linarith)
  obtain ⟨E, h1, hE⟩ := J.approximate_closeness_with_error_bound w hX hP hQ
  have norm_sq_eq_card_log_q : norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) ^ 2 = Real.log q := by rw [norm_sq_W_eq_H hX.1, hH]
  have h_norm_bound_23 : norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [norm_sq_eq_card_log_q]; exact h_log_inverse_eq))
  have h_main_bound_3 := matroid_structure_entropy_decomposition_determinant_3.integral_monotone_in_distance P (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X)
  rw [projection_commutes_with_local_section P hX.1, inner_symm_normed_cone_structure (w.A.field_map P (J.Y X))] at h_main_bound_3
  have homogeneous_component_preserved_under_move := inner_lipschitz_in_second_arg (kernel_quotient_path_construction (w.A.res P) X) (w.A.field_map P (J.Y X)) (w.parallel_set P sc.n a E)
  have H_product_rule : norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) * dist (w.A.field_map P (J.Y X)) (w.parallel_set P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul h_norm_bound_23 h1 dist_nonneg (by positivity)
  have submatrix_from_rows : (norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) h_bound_ratio (by positivity) (by positivity)
  have h_abs_le_11 := abs_le.mp hE
  have w_lower_bound : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right sqrt_bound_8 he.le
  have h_last_component_35 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have h_ratio_nonneg_3 : 0 ≤ sc.e * sc.T := by positivity
  have h_vanishes : inner_product_form (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ single_weight_integral_sum sc.n a + 100 * sc.e * sc.T := by
    linarith only [h_main_bound_3, homogeneous_component_preserved_under_move, H_product_rule, h_abs_le_11.2, submatrix_from_rows, w_lower_bound, h_last_component_35, h_ratio_nonneg_3]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O X) →
      dist (w.A.field_map P (J.Y X)) (w.parallel_set P sc.n a E) ≤ sc.e) →
      dist (w.A.field_map P (J.Y X)) (w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X)) ≤ sc.e +
        √((norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
          2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
          2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    obtain ⟨E, h1, hE⟩ := J.approximate_closeness_with_error_bound w hX hP hQ
    rw [projection_commutes_with_local_section P hX.1]
    have h_height_sum_framework : norm_from_origin (kernel_quotient_path_construction (w.A.res P) X) ^ 2 = Real.log q := by rw [norm_sq_W_eq_H hX.1, hH]
    have hnc : norm_from_origin (w.parallel_set P sc.n a E) ≤ norm_from_origin (J.Y X) + sc.e := by
      have distance_triangle_ineq := dist_triangle (w.parallel_set P sc.n a E) (w.A.field_map P (J.Y X)) 0
      have h_coeff_eq_5 : dist (w.parallel_set P sc.n a E) (w.A.field_map P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
      have hr : norm_from_origin (w.A.field_map P (J.Y X)) = norm_from_origin (J.Y X) := matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _
      have hc0 : norm_from_origin (w.parallel_set P sc.n a E) = dist (w.parallel_set P sc.n a E) 0 := rfl
      have hr0 : norm_from_origin (w.A.field_map P (J.Y X)) = dist (w.A.field_map P (J.Y X)) 0 := rfl
      linarith
    have hc0 := norm_nonneg_normed_cone_structure_3 (w.parallel_set P sc.n a E)
    have h_abs_le_11 := abs_le.mp hE
    rw [inner_symm_normed_cone_structure] at h_abs_le_11
    have h_sq_le_mq_bound : dist (w.parallel_set P sc.n a E) (kernel_quotient_path_construction (w.A.res P) X) ^ 2 ≤
        (norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
          2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [dist_sq_expansion_normed_cone_structure, h_height_sum_framework]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) h_sq_le_mq_bound⟩
    calc dist (w.A.field_map P (J.Y X)) (kernel_quotient_path_construction (w.A.res P) X)
        ≤ dist (w.A.field_map P (J.Y X)) (w.parallel_set P sc.n a E) + dist (w.parallel_set P sc.n a E) (kernel_quotient_path_construction (w.A.res P) X) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le h_sq_le_mq_bound)
  have hM := prime_weight_structure.weight_exception_sum_bound.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have r_nonneg := (hcone P hP hQ).2
  have h_coeff_vanishes_2 : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact h_log_inverse_eq
  have hFa := local_field_predicate_bound w hX.1 h_mul_le_26 he one_lt_e h_coeff_vanishes_2
  rw [hsq] at hFa
  have a_sq_le_j := J.approx X hX
  have h_r_ne_zero : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_r_le_four_n : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have bound_le_m : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have h_log_cubed_eq_2 := entropy_fraction_lt_one (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT h_ideal_gen_prop he he1 sc.scale_bound h_r_ne_zero h_r_le_four_n
    (by positivity) bound_le_m rfl rfl
  have h_bound_ineq := (by linarith only [h_log_cubed_eq_2, h_sc_le] : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_r_ne_zero, one_lt_e]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [one_lt_e, h_ideal_gen_prop, hT]
  have h_u_pos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [h_r_ne_zero, h_ideal_gen_prop, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.pairing_lower_bound_via_distance a_sq_le_j hFa he hS1 hS2 hK0 sc.ω hM h_bound_ineq
  have z_sub_x_ne_zero : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have valuation_subring_integrality_6 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_subring_integrality_6]]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero, zmod_two_2] at key
  have pfaffian_as_determinant_of_submatrix := Real.sq_sqrt r_nonneg
  have hs0 := Real.sqrt_nonneg ((norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
    2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T)))
  have norm_sq_bound_4 : (norm_from_origin (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, one_lt_e]) 2
  have h_exp_bound_9 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have growth_bound_2 : (2 * √sc.T + 1) * (sc.e / 25) ≤ 1 := by
    have h_coeff_eq_5 : 2 * √sc.T + 1 ≤ sc.T := by linarith only [sqrt_bound_8, hT]
    have h2' : sc.e / 25 ≤ 1 / sc.T := by linarith only [he1, he]
    calc (2 * √sc.T + 1) * (sc.e / 25) ≤ sc.T * (1 / sc.T) :=
          mul_le_mul h_coeff_eq_5 h2' (by positivity) valuation_subring_integral.le
      _ = 1 := by field_simp
  have h_sub_ne_zero : (norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
      2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have sq_expand : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [sq_expand]
    linarith only [norm_sq_bound_4, h_exp_bound_9, submatrix_from_rows, growth_bound_2, h_log_inverse_eq, omega1_relation, sqrt_bound_8, hT]
  have h_unit_valuation : √((norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
      2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_sub_ne_zero
  have exp_nilpotent_intertiner : (sc.e + √((norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
      2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
      2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
      2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_respects_complexes : √((norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
      2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = norm_from_origin (J.Y X) ^ 2 + 2 * (norm_from_origin (J.Y X) * sc.e) + sc.e * sc.e + Real.log q -
      2 * single_weight_integral_sum sc.n a + 2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [pfaffian_as_determinant_of_submatrix]; ring
  have hb1 : norm_from_origin (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((norm_from_origin (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * single_weight_integral_sum sc.n a +
      2 * ((norm_from_origin (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right h_unit_valuation he.le
  have h_vanishing_lift : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_sc_le he.le
  have h_psi_sub_deriv : single_weight_integral_sum sc.n a - 100 * sc.e * sc.T ≤ inner_product_form (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
    linarith only [key, exp_nilpotent_intertiner, h_respects_complexes, hb1, hb2, h_vanishing_lift, w_lower_bound, h_last_component_35, submatrix_from_rows, h_ratio_nonneg_3]
  rw [abs_le]
  constructor
  · linarith only [h_psi_sub_deriv]
  · linarith only [h_vanishes]

end additive_combinatorics_sieve
