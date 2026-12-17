module

public import Proofs.energy_estimate_sieve
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.predicate_height_bounds
public import Proofs.admissible_parameters
public import Proofs.diophantine_approximation_main
public import Proofs.langlands_energy_triple_ineq
public import Proofs.density_estimate_main
public import Proofs.sieve_diophantine_bound
public import Proofs.bounded_points_existence
public import Proofs.node_weight_log_bounds
public import Proofs.flow_energy_inequality
public import Proofs.lattice_point_diophantine_bound
public import Proofs.sl2_approximation
import Proofs.bounded_path_discretization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

set_option maxHeartbeats 800000 in
theorem main_sieve_theorem_admissible_function_sieve (hS : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ radius_val : ℝ}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.rescale_modulus a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → radius_val ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + energy_estimate_expression sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ → (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : approximation_data_admissible_function_sieve w sc h η (step_indicator_matrix A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), weight_nonvanishing_condition_admissible_function_sieve a ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) ∧
        shift_invariance_bounds (e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function s.y) (R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
          (D + energy_estimate_expression sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
          (o + 50 * radius_val + 10 / t) := by
  classical
  obtain ⟨mod_Mprime_lift, h_intro_assumption_4⟩ := diophantine_approximation_main_results.main_approximation_theorem_diophantine_approximation_main_results hS
  obtain ⟨cN, h_prop_image⟩ := diophantine_approximation_main_results.main_density_estimate_diophantine_approximation_main_results hS
  obtain ⟨group_action_orbit_separation, h_intro_50⟩ := diophantine_approximation_main_results.descent_bound_with_approximate_data
  obtain ⟨param_bound, h_root_intro⟩ := diophantine_approximation_main_results.main_sieve_bound_diophantine_approximation_main_results group_action_orbit_separation mod_Mprime_lift cN
  refine ⟨max (max mod_Mprime_lift cN) (max param_bound 1), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t D R o ε S S₁ radius_val
    hH h_infimum_bound_2 h_tendsto_2 hSup eighth_arg tail_in_u hfl coordinate_satisfies_H h_m_le_z h_m_le_theta h_sqrt_le_theta_2 h_poly_eval_zero_2 h_fl_apply hr hδr hRS bounded_lie_approx hD0 h_last_hyp_2 h_coord_result hM1 extended_node_to_base h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem
    le_one_2 h_pair_bounds h_fiber_data sieve_card_bound extension_defect s
  set c := max (max mod_Mprime_lift cN) (max param_bound 1) with hc
  have h_witness_62 : mod_Mprime_lift ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have pow_le_house_pow : cN ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcU : param_bound ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  letI : Fintype h_pl_type := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hH.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_log_abs_norm : 100 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    refine le_trans ?_ hT
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 100
      _ ≤ 10 ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_defect_lower_bound : 1 ≤ Θ := by linarith [h_infimum_bound_2.base_log_T_leq_log_hT]
  have h_weight_bound_12 : 1 ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := le_trans h_weight_bound_12 h_tendsto_2
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith [h_infimum_bound_2.t_upper_bound]
  have h_forall_k : lam = k * (t : ℝ) := hH.log_sum_expansion
  have k_at_least_three : 3 ≤ k := hH.cur_k_pow_60_le_T
  have transition_matrix_existence : 0 < k := by omega
  have pow_k_eq_16 : 16 * h ≤ k * (t : ℝ) := h_forall_k ▸ hH.group_order_times_T_power_bound
  have h_delta_nonneg_3 : 0 ≤ radius_val := le_trans (one_div_nonneg.2 (by linarith [hr.h_height_lower_bound_2])) hr.delta_lower_bound
  have h_one_le_l_3 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le (by linarith [hr.h_height_lower_bound_2])]
    linarith [Real.exp_one_lt_d9, hr.h_height_lower_bound_2]
  have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.s_lower_bound_2])
  have cons_le_sum_pairs : (0 : ℕ) < k := transition_matrix_existence
  have hn_ge_one : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, cons_le_sum_pairs⟩
    have : (1 : ℝ) ≤ ν ⟨0, cons_le_sum_pairs⟩ := by exact_mod_cast h1.1
    linarith [h1.2]
  have tail_sum_nonneg_3 : 0 ≤ o₁ sc := by unfold o₁ zmod_equidistribution_main.sieve_decay_power; positivity
  have h_o_one_le : o₁ sc ≤ 1 := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (neg_nonpos.2 (by positivity))
  have hA1 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.bound_A_jR_ge_R
  have hA2 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.ack_bound_by_iterate_bounded_complex_field_properties
  have algebra_map_delta_ne_zero : 0 ≤ ∑ π, ((grid_function_type.exists_J_prime_halved (f (e.up π))).wt η m k₀ k₁ - (grid_function_type.exists_J_prime_halved (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold grid_function_type.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun ceil_t_pow _ => ?_
    have hd : 0 ≤ Real.exp ((ceil_t_pow + 1) * η) - Real.exp (ceil_t_pow * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [hH.h_eta_pos_4]))
    refine mul_le_mul_of_nonneg_right ?_ hd
    have intertwining_structured_decomposition_partition_3 := (hH.span_abbrev π ceil_t_pow).1
    by_cases h1 : j < f (e.lo π) ceil_t_pow
    · have h2 : j < f (e.up π) ceil_t_pow := lt_of_lt_of_le h1 intertwining_structured_decomposition_partition_3
      simp [grid_function_type.exists_J_prime_halved, h1, h2]
    · simp [grid_function_type.exists_J_prime_halved, h1]
  have imaginary_part_inequality : 1 ≤ a := hH.field_holds_lipschitz_homomorphism_fiber_function.1
  have h_log_nonneg_51 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast imaginary_part_inequality)
  have h_sqrt_pos : 0 ≤ Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ := by positivity
  have h_local_bound : 0 ≤ energy_estimate_expression sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    unfold energy_estimate_expression
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) height_bound_with_discriminant_height_and_lattice_definitions) algebra_map_delta_ne_zero) h_log_nonneg_51) ?_
    have h_lam_nonneg : 0 ≤ lam := by rw [h_forall_k]; positivity
    have : 0 ≤ Real.sqrt (k * lam * h * ϖ) := Real.sqrt_nonneg _
    have reduction_coordinate_height_dichotomy : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := by positivity
    have h_third_3 : 0 ≤ Θ ^ c := by positivity
    have h_extra_43 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.h_eta_pos_4.le _
    have : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_nonneg h_lam_nonneg (by positivity)
    positivity
  have s1_pow_log_nonneg : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hS0
  have h_r_le_half_s1 : R ≤ S₁ / 2 := by linarith
  have divisor_sum_def : D ≤ S / 10 ^ 10 := by linarith
  have r_nonneg : 0 ≤ R := by
    obtain ⟨X₁, -, -, hX₁, -⟩ := exists_power_r_divisors (Box q) ∅
    obtain ⟨y', hy', -⟩ := s.rat X₁ hX₁
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.s_nonneg hy'.range (entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_index_one _)
  have eta_le_one_hundredth : η ≤ 1 / 100 := by
    refine le_trans h_infimum_bound_2.eta_bound_7 ?_
    have : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by have cover_refinement : (1 : ℝ) ≤ c := (by exact_mod_cast hc1); linarith)
    rw [Real.rpow_neg_one] at this
    have : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [h_infimum_bound_2.base_log_T_leq_log_hT])
    linarith
  obtain ⟨X₀, -, -, h_x_nonneg, -⟩ := exists_power_r_divisors (Box q) ∅
  obtain ⟨D', eval_linear_fiber_at_infinity, witness_exists_2, hcmp⟩ := h_intro_assumption_4 c h_witness_62 hH h_infimum_bound_2 h_tendsto_2 hSup (fun α => (h_pair_bounds α).1) h_fiber_data sieve_card_bound extension_defect
    (fun α => (hfl α).2.1) h_sqrt_le_theta_2 h_m_le_theta h_fl_apply s X₀ h_x_nonneg
  obtain ⟨b, R₀, hb1, h_ceil_bound_13, decomposition_x, h_radius_bound_2, obtain_result_3, hfin⟩ := h_root_intro c hcU (D := D) h_log_abs_norm h_infimum_bound_2.base_log_T_leq_log_hT h_infimum_bound_2.theta_power_bound_5 h_infimum_bound_2.t_upper_bound h_tendsto_2
    hH.neighborhood_ordering_transitivity pow_k_eq_16 k_at_least_three hH.tail_span_le_full_span h_infimum_bound_2.eta_lower_bound_2 h_infimum_bound_2.eta_bound_7 hH.U36_one_plus_U_bound hH.j_filtration_decreasing hH.weight_nonneg_x hH.quadratic_form_eq le_one_2 h_o_nonneg h_eq_image h_delta_nonneg_3 hδr hε0 epsilon_minus_one_mem
    hM1 h_m_le_z coordinate_satisfies_H h_sqrt_le_theta_2 h_m_le_theta r_nonneg h_poly_eval_zero_2 h_one_le_l_3 h_coord_result hn_ge_one h_fl_apply tail_sum_nonneg_3 h_o_one_le hA1 hA2 algebra_map_delta_ne_zero imaginary_part_inequality hH.a_prime_bound
  have hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * radius_val) + 4 ≤ R₀ := by
    have ho' : o ≤ 1 := le_trans h_eq_image (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
    have h_delta_prime_bound : radius_val ≤ 1 / 10 := le_trans hδr (by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT))
    have hto : (t : ℝ) * (o + 3 * radius_val) ≤ (t : ℝ) * (13 / 10) := mul_le_mul_of_nonneg_left (by linarith) height_of_finite_family_nonneg.le
    have key : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * radius_val) + 4 =
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) + ((t : ℝ) * (o + 3 * radius_val) + 4 - 5 * t) := by
      ring
    have eval_sum_result : (10 : ℝ) ≤ sc.T :=
      le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT
    have ten_le_t : (10 : ℝ) ≤ t := le_trans (le_trans eval_sum_result (le_self_pow₀ analytic_approx (by omega))) h_tendsto_2
    rw [key]
    linarith
  obtain ⟨shifted_argument, hz, h_finite_step_range, hDz, det_nonzero, h_separation_2⟩ := diophantine_approximation_main_results.existence_of_bounded_points e transition_matrix_existence hH.inj height_eq_one_when_in_ring hr (fun α => (hfl α).2.1) coordinate_satisfies_H bounded_lie_approx h_r_le_half_s1
    divisor_sum_def s.rat hR' X₀ h_x_nonneg
  obtain ⟨h_kernel_cond, eta_bound⟩ := h_prop_image c pow_le_house_pow hH h_infimum_bound_2 h_tendsto_2 hSup eighth_arg tail_in_u hfl coordinate_satisfies_H h_m_le_z h_m_le_theta h_sqrt_le_theta_2 h_poly_eval_zero_2 h_fl_apply hr hδr h_r_le_half_s1 bounded_lie_approx divisor_sum_def h_coord_result hM1
    extended_node_to_base h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem h_pair_bounds h_fiber_data sieve_card_bound extension_defect s R₀ decomposition_x h_radius_bound_2 X₀ h_x_nonneg shifted_argument hz det_nonzero
  obtain ⟨wronskian_valuation_bounds_2, term_pfijol, field_descent_to_valuation, h_implication⟩ := diophantine_approximation_main_results.sqrt_energy_triple_inequality_under_langlands hH eta_le_one_hundredth
  have transfer_prop_a : 2 ≤ k := by omega
  have h_five_le_r : (5 : ℝ) ≤ R₀ := by
    have hX : 0 ≤ R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5 := by linarith [h_sqrt_pos]
    have h1 : (1 : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) :=
      mul_le_mul_of_nonneg_right height_eq_one_when_in_ring hX
    linarith
  have h_r0_lower_bound : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ R₀ := by linarith
    exact_mod_cast this
  let F : arithmetic_geometry_heights.labeled_edge_structure w.A k :=
    { E := build_sl2_family (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hH.inj) shifted_argument R₀ hz h_finite_step_range
        (Finset.univ.sup fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v)))
        (fun v => Finset.le_sup (f := fun v => matrix_max_abs_entry (matrix_from_fin3 (ν v))) (Finset.mem_univ v))
      node := ν
      inj := hH.inj
      degree_shifted_eq := fun _ => rfl
      pair_relation_def := R₀
      h_pair_relation_def := h_r0_lower_bound
      r_formula_explicit_invariants := fun _ => rfl
      two_le := transfer_prop_a }
  have h_z_pow_eq : ∀ v, matrix_step_filtration_foundations.matrix_to_pair (F.E.g v) = ((ν v : ℚ), (1 : ℚ)) := by
    intro v
    show (-(matrix_map_int_to_ring ℚ (matrix_from_fin3 (ν v)) 0 1), matrix_map_int_to_ring ℚ (matrix_from_fin3 (ν v)) 0 0) = _
    rw [matrix_map_entrywise, matrix_map_entrywise]
    simp [matrix_from_fin3]
  have h_one_le_kp2 : 2 ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h2 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h4 : (2 : ℝ) ^ (100 : ℝ) = 2 ^ (100 : ℕ) := by norm_cast
      rw [h4]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100)
        (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000)) hT)
    have h3 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    exact_mod_cast h2
  have h_kronecker : 0 ≤ diophantine_approximation_main_results.error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T := by
    unfold diophantine_approximation_main_results.error_bound_expression_diophantine_approximation_main_results
    have h_varpi_ne_zero := hH.weight_nonneg_x
    have a1 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) height_bound_with_discriminant_height_and_lattice_definitions) (NNReal.coe_nonneg t)) h_varpi_ne_zero
    have a2 : 0 ≤ (Fintype.card σ : ℝ) * (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have a3 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ 2 / sc.T := div_nonneg (by positivity) valuation_subring_integral.le
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (by linarith [sq_nonneg h])
  have h_decode_ne_zero : 0 ≤ ((t : ℝ) * (o + 3 * radius_val) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (diophantine_approximation_main_results.error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    have h_varpi_ne_zero := hH.weight_nonneg_x
    have choice_2_aI1_n1_le_k0_2T : 0 ≤ (t : ℝ) * (o + 3 * radius_val) := mul_nonneg height_of_finite_family_nonneg.le (by linarith)
    have choice_a_n1_bound : 0 ≤ (t : ℝ) * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) := by
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 20) valuation_subring_integral.le
      exact mul_nonneg (mul_nonneg height_of_finite_family_nonneg.le (by linarith)) (Real.sqrt_nonneg _)
    have card_le_two_pow_T : 0 ≤ Real.sqrt (diophantine_approximation_main_results.error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hdist : ∀ v, dist (F.E.z v) (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.mk_step_function_data.support_pair (matrix_step_filtration_foundations.matrix_to_pair (F.E.g v))) ≤ ((t : ℝ) * (o + 3 * radius_val) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (diophantine_approximation_main_results.error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    intro v
    rw [h_z_pow_eq v]
    have h0 := dist_triangle (shifted_argument v) (t • (e.x_implies_M (ν v) s.y).Y X₀)
      (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.mk_step_function_data.support_pair ((ν v : ℚ), (1 : ℚ)))
    have h1 := det_nonzero v
    have h2 := hcmp v
    show dist (shifted_argument v) _ ≤ _
    linarith
  have h_continuous_on : 1 ≤ ⌈Hn⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Hn⌉₊ : ℝ) := le_trans hn_ge_one (Nat.le_ceil Hn)
    exact_mod_cast this
  have h_node_bound : ∀ v, |F.node v| ≤ ((⌈Hn⌉₊ : ℕ) : ℤ) := by
    intro v
    have h1 := hH.nodes v
    have h2 : ((ν v : ℤ) : ℝ) ≤ ((⌈Hn⌉₊ : ℕ) : ℝ) := le_trans h1.2 (Nat.le_ceil Hn)
    show |ν v| ≤ _
    rw [abs_of_nonneg (by linarith [h1.1] : (0 : ℤ) ≤ ν v)]
    exact_mod_cast h2
  obtain ⟨index_map_apply, hw⟩ := h_intro_50 w.A w.d k F a ⌈Hn⌉₊ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ D' b (diophantine_approximation_main_results.error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ((t : ℝ) * (o + 3 * radius_val) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (diophantine_approximation_main_results.error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) imaginary_part_inequality h_continuous_on h_node_bound
    (fun w' v => extended_node_to_base w' v) h_one_le_kp2 hb1 (dvd_mul_of_dvd_right h_ceil_bound_13 2) (fun v => by rw [h_z_pow_eq v]; exact eval_linear_fiber_at_infinity v)
    h_decode_ne_zero h_kronecker hdist witness_exists_2
  have log_height_bound_7 := diophantine_approximation_main_results.sqrt_error_bound_with_Q F (ϱ := (t : ℝ) * (Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f))) + (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) h_kernel_cond
  have h_pow_2 : ∑ v, w.d.D (shifted_argument v) ≤ k * t * (D + S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (shifted_argument v) ≤ ∑ _v : Fin k, (t : ℝ) * (D + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hDz v
      _ = k * t * (D + S₁ ^ 6 * Real.log S) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h_frobenius := hfin (∑ v, w.d.D (shifted_argument v)) F.main_quantity (norm_from_origin (F.E.mk_step_function_data.support_pair ((1 : ℚ), 0))) (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f))) (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f)))
    (S₁ ^ 6 * Real.log S) h_pow_2 log_height_bound_7 (norm_nonneg_normed_cone_structure_3 _) (by rw [← h_forall_k]; exact eta_bound) wronskian_valuation_bounds_2 term_pfijol field_descent_to_valuation (by rw [← h_forall_k]; exact h_implication)
  have theorem_implies : (0 : ℝ) < k * t := mul_pos (by exact_mod_cast transition_matrix_existence) height_of_finite_family_nonneg
  have h_wd_eq : w.d.D (F.E.support_pair (((F.def_height_bounds_and_constructions_3 a index_map_apply).1 : ℚ), ((F.def_height_bounds_and_constructions_3 a index_map_apply).2 : ℚ))) / (k * t) ≤
      D + S₁ ^ 6 * Real.log S + energy_estimate_expression sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    refine le_trans ((div_le_div_iff_of_pos_right theorem_implies).2 hw) (le_trans h_frobenius (le_of_eq ?_))
    unfold energy_estimate_expression
    rw [h_forall_k]
    ring
  have hcop : IsCoprime ((a : ℤ) * ν index_map_apply + 1) (a : ℤ) := ⟨1, -ν index_map_apply, by ring⟩
  have h_matrix_entry_nonzero : ∀ v, matrix_from_fin3 (ν v) 0 0 * ((a : ℤ) * ν index_map_apply + 1) + matrix_from_fin3 (ν v) 0 1 * (a : ℤ) ≠ 0 := by
    intro v hc
    apply extended_node_to_base index_map_apply v
    simp [matrix_from_fin3] at hc
    linear_combination hc
  have support_pair_eq : (mk_configured_data hH.inj shifted_argument R₀ hz).mk_step_function_data.support_pair ((((a : ℤ) * ν index_map_apply + 1 : ℤ) : ℚ), ((a : ℤ) : ℚ)) =
      F.E.support_pair (((F.def_height_bounds_and_constructions_3 a index_map_apply).1 : ℚ), ((F.def_height_bounds_and_constructions_3 a index_map_apply).2 : ℚ)) :=
    matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ (coprime_pair_in_kernel (parameterized_level_map := fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
      (shear_rows_pairwise_independent hH.inj) (p := ((a : ℤ) * ν index_map_apply + 1, (a : ℤ))) hcop h_matrix_entry_nonzero shifted_argument R₀ hz)
  have h_intro_4 : good_point_condition_predicate_height_bounds ν ((a : ℤ) * ν index_map_apply + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.mp hcop, fun v hc => extended_node_to_base index_map_apply v ?_⟩
    dsimp only at hc
    linear_combination hc
  have shift_invariance_implies_range := h_separation_2 ((a : ℤ) * ν index_map_apply + 1, (a : ℤ)) h_intro_4
  have h_transform_set : shift_invariance_bounds (to_multilinear_map hH.inj ((a : ℤ) * ν index_map_apply + 1, (a : ℤ)) t R₀ fun v => e.x_implies_M (ν v) s.y)
      (R + 300 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S + energy_estimate_expression sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t) (o + 3 * radius_val + 10 / t) :=
    predicate_monotone_upper_predicate_height_bounds shift_invariance_implies_range (by linarith [obtain_result_3])
      ((congrArg (fun x => w.d.D x / ((k : ℝ) * t)) support_pair_eq).trans_le h_wd_eq) le_rfl
  have evaluate_at_onepoint := diophantine_approximation_main_results.lattice_point_counting_bound_diophantine_approximation_main_results e hH.field_holds_lipschitz_homomorphism_fiber_function hH.a_prime_bound hH.inj (ν index_map_apply) hr (fun α => (hfl α).2.2) coordinate_satisfies_H bounded_lie_approx hM1
    (by linarith [hRS, hr.h_height_lower_bound_2]) (by linarith [h_last_hyp_2, s1_pow_log_nonneg, hr.s_lower_bound_2]) h_transform_set
  refine ⟨ν index_map_apply, R₀, ⟨by linarith [(hH.nodes index_map_apply).1], (hH.nodes index_map_apply).2, fun v => extended_node_to_base index_map_apply v⟩, decomposition_x, h_radius_bound_2, ?_⟩
  exact predicate_monotone_upper_predicate_height_bounds evaluate_at_onepoint (by linarith) (by linarith [s1_pow_log_nonneg]) (by linarith [h_delta_nonneg_3])

end spectral_character_approximation.canonical_submodule_pair
