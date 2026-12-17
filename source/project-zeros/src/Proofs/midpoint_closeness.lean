module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.norm_associativity_bounds
public import Proofs.group_action_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data norm_associativity_integrability

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

set_option maxHeartbeats 800000 in
theorem closeness_estimate_midpoint (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (approx_cond_transform : w.field_sieve_data sc Q a)
    (h_approx_conditions_3 : w.field_sieve_data sc Q b)
    (approx_cond_min : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + b))} (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2)
    {ζ : structure_with_cell_distance_bound w sc q a} {ζ' : structure_with_cell_distance_bound w sc q b} (hζ : approximation_structure_zmod_equidistribution_main ζ) (hζ' : approximation_structure_zmod_equidistribution_main ζ')
    {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) : |inner_product_form (ζ.Y X) (ζ'.Y X) - weighted_integral_sum_additive_combinatorics_sieve sc.n a b| ≤ sieve_decay_power sc 2 ^ 2 / 100 := by
  classical
  obtain ⟨valuation_subring_integral, h_sep, he⟩ := hT
  have upper_tail_sup_2 := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by norm_num) upper_tail_sup_2
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) upper_tail_sup_2
  obtain ⟨S, h_s_def_2⟩ : ∃ S : ℝ, S = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, t_def⟩ : ∃ t : ℝ, t = sc.T ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have ring_hom_row_transfer_2 : (10 : ℝ) ^ 5 ≤ S := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) valuation_subring_integral (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = (10 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (10 : ℝ) 5000, ← Real.rpow_mul (by norm_num),
        show ((5000 : ℕ) : ℝ) * (1 / 1000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_s_def_2]; linarith
  have hS1 : 1 ≤ S := le_trans (by norm_num) ring_hom_row_transfer_2
  have h_t_lower_bound_3 : (1600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) valuation_subring_integral
  clear valuation_subring_integral
  have h_s_le_sq : S ≤ S ^ 2 := by nlinarith
  have hsq : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ S + 1 → r ≤ 2 * S := fun r hr h => by
    rcases le_or_gt r (2 * S) with h' | hc
    · exact h'
    · exfalso
      linarith only [mul_lt_mul' hc.le hc (by linarith : (0 : ℝ) ≤ 2 * S) (by linarith : (0 : ℝ) < r), h, hS1, h_s_le_sq]
  have main_implication : S ^ 2 ≤ sc.T := by
    rw [h_s_def_2, ← Real.rpow_two, ← Real.rpow_mul h_t_pos_2.le]
    calc sc.T ^ (1 / 1000 * 2 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have height_of_finite_family_nonneg : 0 < t := by rw [t_def]; exact Real.rpow_pos_of_pos h_t_pos_2 _
  have height_eq_one_when_in_ring : t ≤ 1 := by rw [t_def]; exact Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have galois_descent_main_group_action_analytic_chart_data : sc.T⁻¹ = t ^ 4 := by
    rw [t_def, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le,
      show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have h_reindex_eq : 1 / sc.T = t ^ 4 := by rw [one_div, galois_descent_main_group_action_analytic_chart_data]
  have h_norm_sq_nonneg : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le height_eq_one_when_in_ring (by norm_num)
  have height_of_pair_u_one : t ^ 2 ≤ t := by nlinarith
  have h_t_pow_four_le_one : t ^ 4 ≤ 1 := by linarith
  have log_q_le_s : Real.log Q ≤ S := by rw [h_s_def_2]; exact pair_second_component
  have h_iter_le : 2 * S ≤ S ^ 2 := by nlinarith
  have h_log_eq : Real.log Q ≤ sc.T / 2 := by linarith
  have h_log_bound_87 : sc.n * Real.log sc.Y ≤ S := by rw [h_s_def_2]; exact h_sep
  have h_ramification_tower : 100 * sc.e * sc.T ≤ t ^ 4 ∧ 1600 * (sc.e * sc.T) ≤ (sc.T ^ 2)⁻¹ := by
    have house_pow_le_pow_house : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg h_t_pos_2.le]; norm_cast
    have h1 : sc.e * sc.T ≤ (sc.T ^ 20)⁻¹ * sc.T :=
      mul_le_mul_of_nonneg_right (he.trans house_pow_le_pow_house.le) h_t_pos_2.le
    have u_pow_pos : (sc.T ^ 20)⁻¹ * sc.T = (sc.T ^ 19)⁻¹ := by field_simp
    have hp : 1600 * sc.T ^ 2 ≤ sc.T ^ 19 := by
      have : sc.T ≤ sc.T ^ 17 := le_self_pow₀ analytic_approx (by norm_num)
      calc 1600 * sc.T ^ 2 ≤ sc.T ^ 17 * sc.T ^ 2 := by gcongr; linarith
        _ = sc.T ^ 19 := by ring
    have h2 : 1600 * (sc.T ^ 19)⁻¹ ≤ (sc.T ^ 2)⁻¹ := by
      rw [show (1600 : ℝ) * (sc.T ^ 19)⁻¹ = 1600 / sc.T ^ 19 by ring, show (sc.T ^ 2)⁻¹ = 1 / sc.T ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ h_t_pos_2 (by nlinarith)
    rw [u_pow_pos] at h1
    have h_ratio_nonneg_3 : 0 ≤ sc.e * sc.T := mul_nonneg sc.chain_edge_lengths_positive.le h_t_pos_2.le
    constructor <;> linarith
  obtain ⟨lam_ge_hundred, term_sdspgb⟩ := h_ramification_tower
  obtain ⟨B, h_bounded_2, hBX⟩ := probabilistic_independence_bounds.exists_independent_rename (ZMod Q) hX.1
  have h_lift_preserves_pair : uniform_random_variable (fun o => (B o, X o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_bounded_2, hX, hBX⟩
  have hB' : uniform_random_variable (shift_label B (lift_vec_to_O X)) := by
    have h := Indep.rel_update h_bounded_2 hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h.1
  have h_degree_bound_10 : Loc B := h_bounded_2.1
  have h_rank_function : is_nonpositive_on_special_set (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := loc_implies_of_construction h_degree_bound_10
  have hFf : stabilizer_of_coloring B (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := W_Z_satisfies_predicate h_degree_bound_10
  have hH : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ^ 2 = Real.log Q := by
    rw [norm_sq_W_eq_H h_degree_bound_10, uniform_random_variable.H h_bounded_2, ZMod.card]
  have h_vanishing_ext : ∀ p : w.A.M.F, stabilizer_of_coloring X p → inner_product_form p (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) = 0 := fun p hp => by
    have h := modular_pair_constructions.indep_add_left_cancels hBX h_rank_function hFf (zero_fixes_every_X (w := w) X) hp
    rw [op_zero_right, zero_cone_shift_subtraction_properties] at h
    rw [inner_symm_normed_cone_structure]; exact h
  have combined_param := ζ.cell Q hQ h_log_eq approx_cond_transform B X h_lift_preserves_pair
  have tower_height_base := ζ'.cell Q hQ h_log_eq h_approx_conditions_3 B X h_lift_preserves_pair
  have mixed_convex_flow := h_cell_distance_bound_2.cell Q hQ h_log_eq approx_cond_min B X h_lift_preserves_pair
  have fx : stabilizer_of_coloring X (ζ.Y X) := ζ.fix X hX
  have successor_x : stabilizer_of_coloring X (ζ'.Y X) := ζ'.fix X hX
  have teichmuller_rep_eval : stabilizer_of_coloring X (h_cell_distance_bound_2.Y X) := h_cell_distance_bound_2.fix X hX
  have norm_sup := approx_cond_transform.squared_norm_approx_error_bound w hB'
  have exponential_growth_bounds_4 := h_approx_conditions_3.squared_norm_approx_error_bound w hB'
  have valuation_of_prime_power_times_element := approx_cond_min.squared_norm_approx_error_bound w hB'
  have h_prob_indep_15 := approx_cond_transform.cross_inner_product_approx w h_approx_conditions_3 hB'
  have h_lipschitz := approx_cond_transform.cross_inner_product_approx w approx_cond_min hB'
  have iBM := h_approx_conditions_3.cross_inner_product_approx w approx_cond_min hB'
  have xA := hζ.sq_norm_eq_integral_sq X hX
  have Y_function_t_eq_s_plus_one := hζ'.sq_norm_eq_integral_sq X hX
  have mM := h_zeta_pow.sq_norm_eq_integral_sq X hX
  have bound_q_P := (log_bound_norm_associativity_integrability approx_cond_transform hB').trans h_log_bound_87
  have block_count_with_ceil := (log_bound_norm_associativity_integrability h_approx_conditions_3 hB').trans h_log_bound_87
  have ceil_ratio_k := (log_bound_norm_associativity_integrability approx_cond_min hB').trans h_log_bound_87
  have I : ∀ {c d : ℕ → ℝ → ℝ≥0} (_ : w.field_sieve_data sc Q c) (_ : w.field_sieve_data sc Q d) (k : ℕ),
      Integrable (fun μ => (c k μ : ℝ) * d k μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun is_special_element_def nonvanishing_evaluation_set k => integrability_a_b_over_mu is_special_element_def.iterative_join.1 nonvanishing_evaluation_set.iterative_join.1 is_special_element_def.le_one nonvanishing_evaluation_set.le_one is_special_element_def.supp k
  have h_midpoint_linear_3 := midpoint_linearity (n := sc.n) (I approx_cond_transform approx_cond_transform) (I approx_cond_transform h_approx_conditions_3)
  have h_midpoint_linear_2 := midpoint_linearity (n := sc.n) (I h_approx_conditions_3 approx_cond_transform) (I h_approx_conditions_3 h_approx_conditions_3)
  have h_midpoint_linear := midpoint_linearity (n := sc.n) (I approx_cond_min approx_cond_transform) (I approx_cond_min h_approx_conditions_3)
  have h_symmetric_in_b := symmetric_in_b sc.n b a
  have symmetric_in_b_2 := symmetric_in_b sc.n ((1 / 2 : ℝ≥0) • (a + b)) a
  have h_symmetric := symmetric_in_b sc.n ((1 / 2 : ℝ≥0) • (a + b)) b
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with hF
  set u := approx_cond_transform.Y (shift_label B (lift_vec_to_O X)) with hu
  set v := h_approx_conditions_3.Y (shift_label B (lift_vec_to_O X)) with boolean_component_weight
  set z := approx_cond_min.Y (shift_label B (lift_vec_to_O X)) with hz
  set x := ζ.Y X with hx
  set y := ζ'.Y X with hy
  set int_matrix_to_complex_matrix := h_cell_distance_bound_2.Y X with unitary_inverse_product
  rw [h_reindex_eq] at xA Y_function_t_eq_s_plus_one mM
  have nu : norm_from_origin u ≤ 2 * S := hsq _ (norm_nonneg_normed_cone_structure_3 _) (by rw [abs_le] at norm_sup; linarith only [norm_sup.2, bound_q_P, lam_ge_hundred, h_t_pow_four_le_one])
  have fin_function_fin_equiv_combinatorics : norm_from_origin v ≤ 2 * S := hsq _ (norm_nonneg_normed_cone_structure_3 _) (by rw [abs_le] at exponential_growth_bounds_4; linarith only [exponential_growth_bounds_4.2, block_count_with_ceil, lam_ge_hundred, h_t_pow_four_le_one])
  have nz : norm_from_origin z ≤ 2 * S := hsq _ (norm_nonneg_normed_cone_structure_3 _) (by rw [abs_le] at valuation_of_prime_power_times_element; linarith only [valuation_of_prime_power_times_element.2, ceil_ratio_k, lam_ge_hundred, h_t_pow_four_le_one])
  have iterate_99 : norm_from_origin x ≤ 2 * S := hsq _ (norm_nonneg_normed_cone_structure_3 _) (by rw [abs_le] at xA; linarith only [xA.2, bound_q_P, h_t_pow_four_le_one])
  have ny : norm_from_origin y ≤ 2 * S := hsq _ (norm_nonneg_normed_cone_structure_3 _) (by rw [abs_le] at Y_function_t_eq_s_plus_one; linarith only [Y_function_t_eq_s_plus_one.2, block_count_with_ceil, h_t_pow_four_le_one])
  have nm : norm_from_origin int_matrix_to_complex_matrix ≤ 2 * S := hsq _ (norm_nonneg_normed_cone_structure_3 _) (by rw [abs_le] at mM; linarith only [mM.2, ceil_ratio_k, h_t_pow_four_le_one])
  have h_finite_place_log : norm_from_origin F ≤ 2 * S := hsq _ (norm_nonneg_normed_cone_structure_3 _) (by rw [hH]; linarith only [log_q_le_s])
  have hSt : t ^ 4 ≤ S * t ^ 4 := le_mul_of_one_le_left (by positivity) hS1
  have scaled_cycle : ∀ j c : w.A.M.F, stabilizer_of_coloring X c → dist (j ⊞₂ F) (c ⊞₂ F) ≤ 1 / sc.T → norm_from_origin j ≤ 2 * S →
      norm_from_origin c ≤ 2 * S → |norm_from_origin j ^ 2 - norm_from_origin c ^ 2| ≤ 2 * t ^ 4 → |inner_product_form j F| ≤ 5 * S * t ^ 4 := by
    intro j c lattice_relation_polynomial_family d1 hj hc hq
    rw [h_reindex_eq] at d1
    have h := inner_product_bound_via_center j c F (h_vanishing_ext c lattice_relation_polynomial_family)
    have s1 : norm_from_origin (j ⊞₂ F) + norm_from_origin (c ⊞₂ F) ≤ 8 * S := by
      have := weight_subadditive_binary j F; have := weight_subadditive_binary c F; linarith
    have p1 : dist (j ⊞₂ F) (c ⊞₂ F) * (norm_from_origin (j ⊞₂ F) + norm_from_origin (c ⊞₂ F)) ≤ t ^ 4 * (8 * S) :=
      mul_le_mul d1 s1 (add_nonneg (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)) (by positivity)
    calc |inner_product_form j F| ≤ _ := h
      _ ≤ (t ^ 4 * (8 * S) + 2 * t ^ 4) / 2 := by gcongr
      _ ≤ 5 * S * t ^ 4 := by linarith only [hSt]
  have hα := scaled_cycle u x fx combined_param nu iterate_99 (by
    rw [abs_le] at norm_sup xA ⊢; constructor <;> linarith only [norm_sup.1, norm_sup.2, xA.1, xA.2, lam_ge_hundred])
  have hβ := scaled_cycle v y successor_x tower_height_base fin_function_fin_equiv_combinatorics ny (by
    rw [abs_le] at exponential_growth_bounds_4 Y_function_t_eq_s_plus_one ⊢; constructor <;> linarith only [exponential_growth_bounds_4.1, exponential_growth_bounds_4.2, Y_function_t_eq_s_plus_one.1, Y_function_t_eq_s_plus_one.2, lam_ge_hundred])
  have hμ := scaled_cycle z int_matrix_to_complex_matrix teichmuller_rep_eval mixed_convex_flow nz nm (by
    rw [abs_le] at valuation_of_prime_power_times_element mM ⊢; constructor <;> linarith only [valuation_of_prime_power_times_element.1, valuation_of_prime_power_times_element.2, mM.1, mM.2, lam_ge_hundred])
  have hmid : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ 1600 * (sc.e * sc.T) := by
    have e1 : norm_from_origin ((2 : ℝ≥0) • z) ^ 2 = 4 * norm_from_origin z ^ 2 := by rw [norm_smul_nnreal]; push_cast; ring
    have e2 : inner_product_form (u ⊞₂ v) ((2 : ℝ≥0) • z) = 2 * inner_product_form z (u ⊞₂ v) := by
      rw [inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure (u ⊞₂ v) z]; push_cast; ring
    have ib := additive_pairing z u v
    have c1 := inner_symm_normed_cone_structure z u
    have c2 := inner_symm_normed_cone_structure z v
    have n1 := norm_sq_expansion u v
    rw [dist_sq_expansion_normed_cone_structure, e1, e2, n1]
    rw [abs_le] at norm_sup exponential_growth_bounds_4 valuation_of_prime_power_times_element h_prob_indep_15 h_lipschitz iBM
    linarith only [norm_sup.1, norm_sup.2, exponential_growth_bounds_4.1, exponential_growth_bounds_4.2, valuation_of_prime_power_times_element.1, valuation_of_prime_power_times_element.2, h_prob_indep_15.1, h_prob_indep_15.2, h_lipschitz.1, h_lipschitz.2, iBM.1, iBM.2, ib, c1, c2,
      h_midpoint_linear_3, h_midpoint_linear_2, h_midpoint_linear, h_symmetric_in_b, symmetric_in_b_2, h_symmetric]
  have h_dist_bound_23 : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ≤ sc.T⁻¹ := by
    have h : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ sc.T⁻¹ ^ 2 := by rw [inv_pow]; linarith only [hmid, term_sdspgb]
    exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 h_t_pos_2.le) two_ne_zero).1 h
  have hγ : |inner_product_form (u ⊞₂ v) F - 2 * inner_product_form z F| ≤ 2 * S * t ^ 4 := by
    have h := cross_inner_product_approx F (u ⊞₂ v) ((2 : ℝ≥0) • z)
    rw [inner_symm_normed_cone_structure F (u ⊞₂ v), inner_symm_normed_cone_structure F ((2 : ℝ≥0) • z), inner_smul_left_nnreal] at h
    push_cast at h
    calc _ ≤ norm_from_origin F * dist (u ⊞₂ v) ((2 : ℝ≥0) • z) := h
      _ ≤ 2 * S * t ^ 4 := by rw [← galois_descent_main_group_action_analytic_chart_data]; exact mul_le_mul h_finite_place_log h_dist_bound_23 dist_nonneg (by linarith)
  have h_delta_nonneg_3 : inner_product_form (u ⊞₂ v) F - inner_product_form u F - inner_product_form v F ≤ 25 * S * t ^ 4 := by
    rw [abs_le] at hγ hα hβ hμ
    linarith only [hγ.1, hγ.2, hα.1, hβ.1, hμ.1, hμ.2]
  have h_deriv_sum_bound := near_associativity_error_bound u v F nu fin_function_fin_equiv_combinatorics h_finite_place_log h_delta_nonneg_3
  have h_irred_poly := near_associativity_error_bound x y F iterate_99 ny h_finite_place_log (δ := 0) (by
    rw [h_vanishing_ext x fx, h_vanishing_ext y successor_x, h_vanishing_ext (x ⊞₂ y) (weighted_triple_approximation.indep_add_mem fx successor_x)]; norm_num)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h_irred_poly
  have imaginary_part_det : dist (y ⊞₂ F) (v ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← h_reindex_eq]; exact tower_height_base
  have dX : dist (x ⊞₂ F) (u ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← h_reindex_eq]; exact combined_param
  have t1 := cross_inner_product_approx (x ⊞₂ F) (y ⊞₂ F) (v ⊞₂ F)
  have t2 := cross_inner_product_approx (v ⊞₂ F) (x ⊞₂ F) (u ⊞₂ F)
  have w_field_2 : norm_from_origin (x ⊞₂ F) ≤ 4 * S := by have := weight_subadditive_binary x F; linarith
  have h_product_ne_bot : norm_from_origin (v ⊞₂ F) ≤ 4 * S := by have := weight_subadditive_binary v F; linarith
  have p1 : norm_from_origin (x ⊞₂ F) * dist (y ⊞₂ F) (v ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul w_field_2 imaginary_part_det dist_nonneg (by linarith)
  have p2 : norm_from_origin (v ⊞₂ F) * dist (x ⊞₂ F) (u ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul h_product_ne_bot dX dist_nonneg (by linarith)
  have c1 := inner_symm_normed_cone_structure (x ⊞₂ F) (v ⊞₂ F)
  have c2 := inner_symm_normed_cone_structure (v ⊞₂ F) (u ⊞₂ F)
  have r1 : √(2 * (25 * S * t ^ 4)) ≤ 8 * S * t ^ 2 := by
    rw [show 8 * S * t ^ 2 = √((8 * S * t ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right h_s_le_sq (by positivity : (0 : ℝ) ≤ t ^ 4), (by positivity : (0 : ℝ) ≤ S ^ 2 * t ^ 4)])
  have hA1 : S * t ^ 4 ≤ S ^ 2 * t ^ 2 := mul_le_mul h_s_le_sq h_norm_sq_nonneg (by positivity) (by positivity)
  have hA2 : S ^ 2 * t ^ 2 ≤ S ^ 2 * t := mul_le_mul_of_nonneg_left height_of_pair_u_one (by positivity)
  have q_bracket_bound : 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 16 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 * S)]
  have r2 : 25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 41 * S ^ 2 * t ^ 2 := by linarith only [q_bracket_bound, hA1]
  have real_inequality_convexity : √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 10 * S * t := by
    rw [show 10 * S * t = √((10 * S * t) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [r2, sq_nonneg (S * t)])
  have pm_identity : 3 * (2 * S) * √(2 * (25 * S * t ^ 4)) ≤ 48 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 6 * S)]
  have ev_negation_identity : 4 * (2 * S) * √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 80 * S ^ 2 * t := by
    linarith only [mul_le_mul_of_nonneg_left real_inequality_convexity (by positivity : (0 : ℝ) ≤ 8 * S)]
  have fin : 25000 * (S ^ 2 * t) ≤ sieve_decay_power sc 2 ^ 2 := by
    have h_st_eq : S ^ 2 * t = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) := by
      rw [Real.rpow_add h_t_pos_2, Real.rpow_mul h_t_pos_2.le, Real.rpow_two, h_s_def_2, t_def]
    have exponential_bound_k_bounded_field_degree_framework : sieve_decay_power sc 2 ^ 2 = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) * sc.T ^ (29 / 1125 : ℝ) := by
      unfold sieve_decay_power
      rw [← Real.rpow_add h_t_pos_2, ← Real.rpow_two, ← Real.rpow_mul h_t_pos_2.le]
      congr 1
      norm_num
    have hundred_q_pow_le : S ≤ sc.T ^ (29 / 1125 : ℝ) := by
      rw [h_s_def_2]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [exponential_bound_k_bounded_field_degree_framework, ← h_st_eq]
    have h0 : 0 ≤ S ^ 2 * t := by positivity
    have linear_bound_sq : (25000 : ℝ) ≤ S := le_trans (by norm_num) ring_hom_row_transfer_2
    linarith only [mul_le_mul_of_nonneg_left hundred_q_pow_le h0, mul_le_mul_of_nonneg_left linear_bound_sq h0]
  have hx0 := h_vanishing_ext x fx
  have hy0 := h_vanishing_ext y successor_x
  rw [abs_le] at h_deriv_sum_bound h_irred_poly h_prob_indep_15 hα hβ t1 t2 ⊢
  constructor <;> linarith only [h_deriv_sum_bound.1, h_deriv_sum_bound.2, h_irred_poly.1, h_irred_poly.2, h_prob_indep_15.1, h_prob_indep_15.2, hα.1, hα.2, hβ.1, hβ.2, t1.1, t1.2,
    t2.1, t2.2, c1, c2, p1, p2, hx0, hy0, lam_ge_hundred, q_bracket_bound, pm_identity, ev_negation_identity, hA1, hA2, hSt, fin]

end spectral_character_approximation.zmod_equidistribution_main
