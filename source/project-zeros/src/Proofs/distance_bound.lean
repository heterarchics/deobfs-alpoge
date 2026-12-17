module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.stability_sieve_estimate
public import Proofs.power_decay_estimate
public import Proofs.tower_approximation_bounds
public import Proofs.good_point_box_construction
public import Proofs.monotone_sieve_bounds
public import Proofs.sieve_variance_bounds
public import Proofs.rounding_error_bounds
public import Proofs.box_lift_integral_sums
import Proofs.kernel_equivariance_local
import Proofs.independent_family_props
import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.distance_bound_existence_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def distance_bound_existence : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁] [NeZero select_dimension] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ →
    sc.T ^ C * select_dimension ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure →
    Real.log integral_fixed_point_structure + Real.log h + 40 * Real.log sc.T ≤ US → Real.log integral_fixed_point_structure ≤ US → 2 * Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₁ → zc ≤ Real.log select_dimension → h_real_value ≤ Real.log Q → Real.log q₁ ≤ z →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
        ∀ (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
          uniform_random_variable (fun o => (B' o, Z o)) →
            dist ((combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
                kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
              ((combine_box_elements h select_dimension R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
              C * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt (Fintype.card (integral_section_main Φ β r))

theorem distance_bound_holds : distance_bound_existence := by
  obtain ⟨c₁, C₁, hL⟩ := main_stability_proposition_main_sieve_estimate_3
  obtain ⟨c₂, C₂, hI⟩ := main_estimate.main_estimate_proved
  obtain ⟨c₃, valuation_compat_expansion⟩ := tower_approximation.existence_of_constant_for_main_result
  refine ⟨max c₁ (max c₂ c₃) + 1,
    max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))),
    le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ R₀ hN hR hM1 bounded_section_degree hq₁ h_det_ne_zero hτ inverse_in_a_prime h_param_7 h_mem_12
    linear_le_tower h_log_bound_54 h_deform h_l_bound h_l_zero hR₀ h_last_11 J ζ hζ B' Z h_omega_bound_2
  set K := max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))) with hK
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with matrix_def_proof
  have hE := hR.env
  have h_t_lower_bound : (10 : ℝ) ^ 5000 ≤ sc.T := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_t_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have hR1 := main_hypothesis_bundle_main_sieve_estimate.mono ((le_max_left c₁ (max c₂ c₃)).trans (Nat.le_succ _)) hR
  have valuation_compat := main_hypothesis_bundle_main_sieve_estimate.mono (((le_max_left c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have mono_bound_2 := main_hypothesis_bundle_main_sieve_estimate.mono (((le_max_right c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have h_scaled_bound : ∀ C' : ℝ, C' ≤ K → sc.T ^ C' * select_dimension ≤ Q := fun C' hC' =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le analytic_approx hC') (Nat.cast_nonneg _)) h_det_ne_zero
  have c1_le_k : C₁ ≤ K := le_max_left _ _
  have c2_le_k : C₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have b_mem_m : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have h_sum_bound_3 : ∀ k, 0 ≤ zmod_equidistribution_main.sieve_decay_power sc k := fun k => block_matrix_cone_estimates.main_variance_and_approximation_bounds.sc9_nonneg sc k
  have h₀ : ∀ v : Fin 3, dist ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
        (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
      ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
      |C₁| * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M := fun v =>
    (hL hN hR1 bounded_section_degree hq₁ (h_scaled_bound C₁ c1_le_k) hτ inverse_in_a_prime h_param_7 h_log_bound_54 h_deform h_l_bound h_l_zero J ζ hζ v B' Z h_omega_bound_2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (h_sum_bound_3 6)) (Real.sqrt_nonneg _))
  have h₁ := (hI hN valuation_compat bounded_section_degree (h_scaled_bound C₂ c2_le_k) h_deform hτ inverse_in_a_prime h_mem_12 linear_le_tower h_l_bound hR₀ h_last_11 J B' Z h_omega_bound_2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) (h_sum_bound_3 7)) omega1_relation)
  have h_log_q_bound_5 : Real.log q₁ ≤ US := by
    have a1 := hR.U_at_least_100
    have a2 := hR.u_upper_bound
    have a3 := Real.log_nonneg analytic_approx
    have a_le_t_minus_invR_times_J_with_Q : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
    linarith only [h_l_zero, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q]
  have hIR := valuation_compat_expansion (Q := Q) (select_dimension := select_dimension) hN mono_bound_2 h_mem_12 h_log_q_bound_5 hR₀ J ζ hζ
  have height_product_bound : sc.T ≤ h := by
    have a1 := hE.t_upper_bound
    exact le_trans (le_self_pow₀ analytic_approx (by omega)) a1
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le valuation_subring_integral height_product_bound
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by
    have := hN.h_r_ge_one_2
    have : 1 ≤ total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast this
  have h_a_eq_rho_a_prime : 0 < scaled_height h * total_step_count β r := by
    unfold scaled_height
    positivity
  set t : ℝ≥0 := Real.toNNReal (scaled_height h * total_step_count β r) with h_t_def_2
  have ht : 0 < t := Real.toNNReal_pos.mpr h_a_eq_rho_a_prime
  have log_bound_32 : (t : ℝ) = scaled_height h * total_step_count β r := Real.coe_toNNReal _ h_a_eq_rho_a_prime.le
  have htT : sc.T ≤ (t : ℝ) := by
    rw [log_bound_32]
    unfold scaled_height
    nlinarith only [rho_cont_diff, height_bound_with_discriminant_height_and_lattice_definitions, height_product_bound]
  have hc := zmod_equidistribution_main.approximate_map_distance_bound (k := 3) (by norm_num) coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate ht
    (fun i => half_sum_def (some (three_point_finset i)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
    (fun i => half_sum_def (some (three_point_finset i)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction))
    (fun p => zmod_shift_add p.1 p.2) global_zeta_properties.box_pair_to_product_map
    (mul_nonneg (mul_nonneg (abs_nonneg _) (h_sum_bound_3 6)) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (h_sum_bound_3 5)) (fun i => (hIR i).1) (fun i => (hIR i).2) h_omega_bound_2 h₀ h₁
  have h_mul_le_eps_2 := truncated_sequence_sieve_bounds.sieve_auxiliary_monotone_in_k analytic_approx (show 6 ≤ 8 by norm_num)
  have h_mul_le_eps := truncated_sequence_sieve_bounds.sieve_auxiliary_monotone_in_k analytic_approx (show 5 ≤ 6 by norm_num)
  have mul_le_mul_eps := truncated_sequence_sieve_bounds.sieve_auxiliary_monotone_in_k analytic_approx (show 5 ≤ 8 by norm_num)
  have valuation_power_ratio_2 : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_sqrt_tail_sum : Real.sqrt (zmod_equidistribution_main.sieve_decay_power sc 7) ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_sqrt_bound_26 : Real.sqrt (zmod_equidistribution_main.sieve_decay_power sc 6 * sc.T ^ (1 / 2000 : ℝ)) ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_add valuation_subring_integral, Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have height_eq_one_when_in_ring : 1 / (t : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := (one_div_le_one_div_of_le valuation_subring_integral htT).trans valuation_power_ratio_2
  have proper_analytic_data_4 : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_omega_bound_2).1
  have hf : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := ceiling_step_count β r)
    have b : (1 : ℝ) ≤ ceiling_step_count β r + 1 := by
      have := (Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ ceiling_step_count β r)
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) (one_le_pow₀ analytic_approx)
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_q_le_fixed : (Q : ℝ) ≤ integral_fixed_point_structure := le_trans (le_mul_of_one_le_left h_log_height_nonneg_2.le hf) bounded_section_degree
  have log_q_le_log_int : Real.log Q ≤ Real.log integral_fixed_point_structure := Real.log_le_log h_log_height_nonneg_2 h_q_le_fixed
  have card_lt_bound : (Fintype.card (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) : ℝ) = (Q : ℝ) ^ Fintype.card (integral_section_main Φ β r) := by
    rw [Fintype.card_pi]
    push_cast [ZMod.card, Finset.prod_const, Finset.card_univ]
    rfl
  have hH : H B' ≤ M * Real.log Q := by
    have := additive_combinatorics_sieve.entropy_upper_bound_log_card proper_analytic_data_4.1
    rw [card_lt_bound, Real.log_pow] at this
    exact this
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have h_kernel_norm_sq : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ^ 2 ≤ M * sc.T ^ (1 / 1000 : ℝ) := by
    rw [norm_sq_W_eq_H proper_analytic_data_4.1]
    refine hH.trans (mul_le_mul_of_nonneg_left ?_ omega1_relation)
    have := Real.log_nonneg (show (1 : ℝ) ≤ integral_fixed_point_structure from le_trans (by exact_mod_cast NeZero.one_le) h_q_le_fixed)
    linarith only [log_q_le_log_int, linear_le_tower, this]
  have hu : Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) = sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hv1 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') + 1 ≤ 2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ)) := by
    have a : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := by
      rw [← hu, ← Real.sqrt_mul omega1_relation]
      exact (le_abs_self _).trans (Real.abs_le_sqrt h_kernel_norm_sq)
    have b : 1 ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le b_mem_m hv1
    linarith only [a, b]
  have h_choose_second : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') + 1 := by
    unfold entropy_decomposition_determinant.normed_smul_metric_space.norm_from_origin
    positivity
  have hA : |C₁| * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M + 4 * zmod_equidistribution_main.sieve_decay_power sc 5 + 1 / (t : ℝ) ≤
      (|C₁| + 5) * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M := by
    have alpha_plus_three_le_two_pow_i_two : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M := le_mul_of_one_le_right (h_sum_bound_3 6) b_mem_m
    linarith only [alpha_plus_three_le_two_pow_i_two, h_mul_le_eps, height_eq_one_when_in_ring]
  have H_product_rule : (|C₁| * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M + 4 * zmod_equidistribution_main.sieve_decay_power sc 5 + 1 / (t : ℝ)) *
      (norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') + 1) ≤
      (2 * (|C₁| + 5)) * M * (zmod_equidistribution_main.sieve_decay_power sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
    have p0 : 0 ≤ (|C₁| + 5) * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M :=
      mul_nonneg (mul_nonneg (by positivity) (h_sum_bound_3 6)) (Real.sqrt_nonneg _)
    calc _ ≤ ((|C₁| + 5) * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M) * (2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hA log_lead_exists h_choose_second p0
      _ = 2 * (|C₁| + 5) * (Real.sqrt M * Real.sqrt M) * (zmod_equidistribution_main.sieve_decay_power sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt omega1_relation]
  have half_pow_sq : Real.sqrt ((|C₁| * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M + 4 * zmod_equidistribution_main.sieve_decay_power sc 5 + 1 / (t : ℝ)) *
      (norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') + 1)) ≤ Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * zmod_equidistribution_main.sieve_decay_power sc 8 := by
    calc _ ≤ Real.sqrt ((2 * (|C₁| + 5)) * M * (zmod_equidistribution_main.sieve_decay_power sc 6 * sc.T ^ (1 / 2000 : ℝ))) := Real.sqrt_le_sqrt H_product_rule
      _ = Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * Real.sqrt (zmod_equidistribution_main.sieve_decay_power sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
          rw [Real.sqrt_mul (x := 2 * (|C₁| + 5) * M) (by positivity),
            Real.sqrt_mul (x := 2 * (|C₁| + 5)) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h_sqrt_bound_26 (by positivity)
  have he1 : Real.sqrt (|C₂| * zmod_equidistribution_main.sieve_decay_power sc 7 * M) ≤ Real.sqrt |C₂| * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt M := by
    rw [Real.sqrt_mul (x := |C₂| * zmod_equidistribution_main.sieve_decay_power sc 7) (mul_nonneg (abs_nonneg _) (h_sum_bound_3 7)),
      Real.sqrt_mul (x := |C₂|) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sqrt_tail_sum (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have i0 : |C₁| * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt M ≤ |C₁| * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_mul_le_eps_2 (abs_nonneg _)) (Real.sqrt_nonneg _)
  have choice_triple_product_bound_choice_cardinality_bounds_3 : zmod_equidistribution_main.sieve_decay_power sc 8 ≤ zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt M := le_mul_of_one_le_right (h_sum_bound_3 8) b_mem_m
  have log_approx_bound_2 : 100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have contrapositive_vanishing_witt_vector := mul_le_mul_of_nonneg_right log_approx_bound_2 (mul_nonneg (h_sum_bound_3 8) (Real.sqrt_nonneg M))
  refine hc.trans ?_
  linarith only [i0, he1, half_pow_sq, mul_le_mul_eps, h_mul_le_eps_2, height_eq_one_when_in_ring, choice_triple_product_bound_choice_cardinality_bounds_3, contrapositive_vanishing_witt_vector]

end spectral_character_approximation.main_sieve_estimate.distance_bound_existence_2
