module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.independence_norm_bounds
public import Proofs.bilinear_form_distance_bound
public import Proofs.union_measure_bounds
public import Proofs.main_approximation_property
public import Proofs.sieve_variance_estimate
public import Proofs.weighted_sum_norm_bounds
public import Proofs.split_inner_product_id
public import Proofs.large_sieve_existence
public import Proofs.box_refinement_exists
public import Proofs.sieve_variance_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

def main_hypothesis_prop_block_matrix_cone_estimates : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ →
    sc.T ^ C * select_dimension ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log select_dimension → h_real_value ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
        ∀ (v : Fin 3) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
          uniform_random_variable (fun o => (B' o, Z o)) →
            norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 - C * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ inner_product_form (((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z) ⊞₂ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o)))

set_option maxHeartbeats 800000 in
theorem main_hypothesis_holds_block_matrix_cone_estimates : main_hypothesis_prop_block_matrix_cone_estimates := by
  obtain ⟨supported_by_K_only, hL⟩ := main_variance_and_approximation_bounds.large_sieve_exists
  obtain ⟨cS, admissible_sublattice, hS⟩ := main_variance_and_approximation_bounds.rel_update
  obtain ⟨cN, galois_descent_framework, mem_adjoin_inverse_eval⟩ := main_variance_and_approximation_bounds.sqrt_sum_bound_by_sqrt_product
  obtain ⟨tower_height_base, box_combined_bound, hB⟩ := main_variance_and_approximation_bounds.round_gamma_bounds
  refine ⟨max (max supported_by_K_only cS) (max (max cN tower_height_base) 2000),
    max 10 (|galois_descent_framework| + 14 * Real.sqrt |box_combined_bound| + 3 * Real.sqrt |box_combined_bound| * |admissible_sublattice|), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ hN hR bounded_section_degree hq₁ hQ hY hl₁ hl₂ hl2 hypothesis_14_2 hypothesis_19 h_witness_13
    J ζ hζ v B' Z hU
  have hr_applied := hR.mono ((le_max_left supported_by_K_only cS).trans (le_max_left _ _))
  have hRS := hR.mono ((le_max_right supported_by_K_only cS).trans (le_max_left _ _))
  have h_s_eq := hR.mono ((le_max_left cN tower_height_base).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h_subalgebra_le := hR.mono ((le_max_right cN tower_height_base).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have t_lower_bound_7 : 2000 ≤ max (max supported_by_K_only cS) (max (max cN tower_height_base) 2000) := (le_max_right _ 2000).trans (le_max_right _ _)
  set K : ℝ := |galois_descent_framework| + 14 * Real.sqrt |box_combined_bound| + 3 * Real.sqrt |box_combined_bound| * |admissible_sublattice| with hK
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with matrix_def_proof
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have place_log_norm_bound : M ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.size_le_t_pow
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  have hUS : US ≤ sc.T ^ (1 / 1000 : ℝ) := hR.us_le_sc_bound
  have h_bound_chain : sc.T ^ 2 ≤ h :=
    le_trans (pow_le_pow_right₀ analytic_approx (le_trans (by norm_num) t_lower_bound_7)) hR.env.t_upper_bound
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) h_bound_chain
  have h_ratio_eq_lam : 0 ≤ Real.log h := Real.log_nonneg norm_le_one_2
  have hf : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ _)]))
      (one_le_pow₀ analytic_approx)
  have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have select_dim_pos : (0 : ℝ) < select_dimension := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne select_dimension)
  have h_q_le_fixed : (Q : ℝ) ≤ integral_fixed_point_structure := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) bounded_section_degree
  have h_log_integral : Real.log integral_fixed_point_structure ≤ US := by linarith
  have h_l_bound : Real.log Q ≤ US := (Real.log_le_log q_pos_3 h_q_le_fixed).trans h_log_integral
  obtain ⟨Q₂, q_one_2, Q₃, i₁, i₂, i₃, hQ₂, term_cvlogn, h_remaining_13, h_adjoin_bound, h_inv_sq_pos, h_log_bound_52, obtain_last_2, ⟨J₂⟩, ⟨linear_combination_problem_instance_parameters⟩⟩ :=
    hL hN hr_applied bounded_section_degree hl₁ hl₂ h_witness_13
  obtain ⟨A, hAU⟩ := main_variance_and_approximation_bounds.entropy_dual_neg (Q₂ := Q₂) B' Z hU
  have quadratic_form_bound_2 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have pos_lower_bound : (0 : ℝ) < q_one_2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q_one_2)
  have q2_le_bound : (Q₂ : ℝ) ≤ q_one_2 := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hf) term_cvlogn
  have h_log_bound_119 : Real.log q_one_2 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_nonneg_52 : 0 ≤ Real.log q_one_2 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q_one_2))
  have h_clear_denom : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log quadratic_form_bound_2 q2_le_bound).trans h_log_bound_119
  have h_log_bound_18 : Real.log Q₃ ≤ sc.T ^ (1 / 1000 : ℝ) := obtain_last_2.trans hUS
  have q_ge_four : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    calc (Q : ℝ) * sc.T ^ 4 = sc.T ^ 2 * sc.T ^ 2 * Q := by ring
      _ ≤ h * sc.T ^ 2 * Q := by gcongr
      _ ≤ Q₂ := hQ₂
  set C : ℝ := max 10 K with h_c_def_3
  have h_main_result_2 : (10 : ℝ) ≤ C := le_max_left _ _
  have h_analyticity_2 : (1 : ℝ) ≤ sc.T ^ C := Real.one_le_rpow analytic_approx (by linarith)
  have dim_le_q : (select_dimension : ℝ) ≤ Q := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h_analyticity_2) hQ
  have h_le_submodule : M ≤ sc.T ^ C := place_log_norm_bound.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by linarith))
  have h_dim_bound_2 : M * select_dimension ≤ Q := le_trans (mul_le_mul_of_nonneg_right h_le_submodule (Nat.cast_nonneg _)) hQ
  have h_nonneg_product_11 := main_variance_and_approximation_bounds.beta_root_bound t_lower_bound_7 hN hR
  have witness_exists_2 := main_variance_and_approximation_bounds.complex_box_distance_bound eval2_homogeneous_scaling_compatible_embedding_lifting hN.h_r_ge_one_2 h_nonneg_product_11 place_log_norm_bound J₂ linear_combination_problem_instance_parameters ζ hζ h_adjoin_bound h_log_bound_18 h_remaining_13 h_log_bound_119 h_clear_denom hq₁
    q_ge_four dim_le_q h_dim_bound_2 v A B' Z hAU
  have h_intro_59 := hS hN hRS bounded_section_degree term_cvlogn hY hQ₂ hl₁ h_log_integral h_inv_sq_pos h_log_bound_52 J J₂ v A B' Z hAU
  have is_open_n := mem_adjoin_inverse_eval hN h_s_eq bounded_section_degree term_cvlogn hY hQ₂ hl₁ h_log_integral h_inv_sq_pos h_log_bound_52 J J₂ v A B' Z hAU
  have h_l1_norm_height := hB hN h_subalgebra_le term_cvlogn h_inv_sq_pos h_log_bound_52 h_l_bound hl2 h_witness_13 J₂ ζ hζ v A B' Z hAU
  have hSp := main_variance_and_approximation_bounds.split (half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
    (half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)) (half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
    A B' Z hAU
  have hC := main_variance_and_approximation_bounds.bilinear_form_distance_bound_main_variance_and_approximation_bounds _ _ _ _ le_rfl le_rfl hSp.1 hSp.2.1 hSp.2.2.1 hSp.2.2.2
  have bounded_height_and_index_main_implication := main_variance_and_approximation_bounds.sc9_nonneg sc 5
  have hκ₁ : sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * Real.log q_one_2) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    refine main_variance_and_approximation_bounds.bounded_by_main_variance_and_approximation_bounds eval2_homogeneous_scaling_compatible_embedding_lifting (by positivity)
      (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)) (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add valuation_subring_integral]
      exact (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul place_log_norm_bound h_log_bound_119 h_log_nonneg_52 (by positivity)).trans e
  have hτ₂ : M * select_dimension / Q ≤ sc.T ^ (-2 : ℝ) := by
    rw [div_le_iff₀ q_pos_3]
    have e1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C := by
      rw [← Real.rpow_add valuation_subring_integral]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by linarith)
    calc M * select_dimension ≤ sc.T ^ (1 / 1000 : ℝ) * select_dimension := mul_le_mul_of_nonneg_right place_log_norm_bound (Nat.cast_nonneg _)
      _ ≤ sc.T ^ (-2 : ℝ) * sc.T ^ C * select_dimension := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
      _ = sc.T ^ (-2 : ℝ) * (sc.T ^ C * select_dimension) := by ring
      _ ≤ sc.T ^ (-2 : ℝ) * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hκ₂ : sqrt_three_tau_power_plus_tau_h (M * select_dimension / Q) (M * Real.log q_one_2) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    refine main_variance_and_approximation_bounds.bounded_by_main_variance_and_approximation_bounds eval2_homogeneous_scaling_compatible_embedding_lifting (by positivity) hτ₂ (by positivity) ?_
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      rw [← Real.rpow_add valuation_subring_integral]
      exact (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 + 1 / 1000 : ℝ) ≤ 1)).trans
        (Real.rpow_one _).le
    exact (mul_le_mul place_log_norm_bound h_log_bound_119 h_log_nonneg_52 (by positivity)).trans e
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by
    have : 1 ≤ total_step_count β r := by unfold total_step_count; have := hN.h_r_ge_one_2; omega
    exact_mod_cast this
  have h_factorization_3 : zmod_equidistribution_main.sieve_decay_power sc 5 / (total_step_count β r : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := div_le_self bounded_height_and_index_main_implication rho_cont_diff
  have h_tail_sum_le_3 : zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (main_variance_and_approximation_bounds.monotone_1_le_5 sc) (Real.sqrt_nonneg _)
  have t1 : 2 * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt M := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left h_tail_sum_le_3 (by norm_num)
  have t2 : 8 * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * Real.log q_one_2) ≤ 8 * zmod_equidistribution_main.sieve_decay_power sc 5 :=
    mul_le_mul_of_nonneg_left hκ₁ (by norm_num)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 2 * zmod_equidistribution_main.sieve_decay_power sc 5 / (total_step_count β r : ℝ) ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 5 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h_factorization_3 (by norm_num)
  have symplectic_action_implies_matrix_en : 2 * sqrt_three_tau_power_plus_tau_h (M * select_dimension / Q) (M * Real.log q_one_2) ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 5 :=
    mul_le_mul_of_nonneg_left hκ₂ (by norm_num)
  have h_local_choice : 2 * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt M + 8 * zmod_equidistribution_main.sieve_decay_power sc 5 + 2 * zmod_equidistribution_main.sieve_decay_power sc 5 + 2 * zmod_equidistribution_main.sieve_decay_power sc 5 =
      2 * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt M + 12 * zmod_equidistribution_main.sieve_decay_power sc 5 := by ring
  have hδ := witness_exists_2.trans ((add_le_add (add_le_add (add_le_add t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) symplectic_action_implies_matrix_en).trans h_local_choice.le)
  have hA := main_variance_and_approximation_bounds.square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) valuation_subring_integral.le omega1_relation h_l1_norm_height.1
  have hX := main_variance_and_approximation_bounds.square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) valuation_subring_integral.le omega1_relation h_l1_norm_height.2.1
  have hF := main_variance_and_approximation_bounds.square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) valuation_subring_integral.le omega1_relation h_l1_norm_height.2.2
  have hP := (spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.norm_subadditive_norm_group_action_properties ((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A)
    ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')).trans
    (add_le_add le_rfl (spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.norm_subadditive_norm_group_action_properties ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z)
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')))
  have hε := h_intro_59.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self admissible_sublattice) bounded_height_and_index_main_implication)
    (Real.sqrt_nonneg M))
  have hfin := main_variance_and_approximation_bounds.sieve_error_term_bounds hC is_open_n (norm_nonneg_normed_cone_structure_3 _) hA (norm_nonneg_normed_cone_structure_3 _) (by linarith) dist_nonneg hδ dist_nonneg hε
    (by positivity) bounded_height_and_index_main_implication (main_variance_and_approximation_bounds.growth_bound_main_variance_and_approximation_bounds sc) omega1_relation (spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.sqrt_le_self_nat _)
  have hKC : K * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M ≤ C * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) omega1_relation
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates
