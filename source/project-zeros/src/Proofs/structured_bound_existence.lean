module
public import Proofs.box_approximation_construction
public import Proofs.scaled_approximation_bound
public import Proofs.locality_smoothed_measure
public import Proofs.sieve_equidistribution_estimate
public import Proofs.approximation_transfer_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.structured_bound_constant_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.main_approximation_existence

theorem existence_of_constant_for_structured_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → parameter_structure_modular_frame_parameters β r sc h_real_value US integral_fixed_point_structure Q →
    ∀ (J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (Φ := Φ) (β := β) (r := r) h η k₀ x).iterative_join h η))
      (h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      corner_distance_structure (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)
          ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) →
      ∀ i : Fin 3, approximable_by_ball (half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset i)) Q
        (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sc.G ^ 2) (2 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q _ _ hN hR hS J h_approx_field box_extension_bound i
  have hT := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hβ := hN.beta_pos_x
  have mod_range_le := hN.beta_bound_4
  have h_ceil_nonneg : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have r_le_ceiling : 1200 * (r : ℝ) ≤ ceiling_step_count β r := by
    have hc : 60 * (r : ℝ) / β ≤ ceiling_step_count β r := Nat.le_ceil _
    have h1 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      nlinarith
    linarith
  have rho_pos : (1 : ℝ) ≤ total_step_count β r := by
    unfold total_step_count
    push_cast
    linarith
  have h_cast_nonneg_4 : (ceiling_step_count β r : ℝ) ≤ Θ := hR.ceiling_step_bound
  have h_scaled_bound_le_threshold : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h_theta_nonneg_2 : 0 ≤ Θ := le_trans h_ceil_nonneg h_cast_nonneg_4
    have h1 : Θ ^ 2000 ≤ sc.T := hR.env.theta_power_bound_5
    calc Θ = (Θ ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h_theta_nonneg_2 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h_theta_nonneg_2 _) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have h_unit_valuation : (3 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : (3 : ℝ) ^ 2000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 10) 2000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (3 : ℝ) ^ 2000 ≤ sc.T := le_trans h0 hT.1
    calc (3 : ℝ) = ((3 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = sc.T ^ (1 / 2000 : ℝ) := by norm_num
  have pfaffian_as_determinant_of_submatrix : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hρ : (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (ceiling_step_count β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hinv : (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ rho_pos
    have radius_bound_2 : ((2 * r : ℝ≥0) : ℝ) = 2 * r := by push_cast; ring
    rw [radius_bound_2, pfaffian_as_determinant_of_submatrix]
    have hss := mul_le_mul_of_nonneg_right h_unit_valuation (le_trans (by norm_num) h_unit_valuation)
    linarith
  have boolean_component_weight : ∀ u : ℤ, some (three_point_finset i) = some u → |u| ≤ 2 := by
    intro u hu
    cases hu
    fin_cases i <;> simp [three_point_finset]
  have hQ' : ∀ _α : integral_section_main Φ β r, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (Q : ℝ) := by
    intro _
    have h1 := hS.2.2.2.2
    have h_tau_2 : 0 ≤ sc.τ * (Q : ℝ) := mul_nonneg sc.tau_positive_2.le (Nat.cast_nonneg _)
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left     h_indep_family_2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hy)
      linarith
    · nlinarith
  have q_pos_3 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have prime_le_pb : (Q : ℝ) ≤ integral_fixed_point_structure := by
    have a1 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have hk := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    exact le_trans (le_mul_of_one_le_left q_pos_3.le hk) hS.1
  have nonvanishing_log_representation : ∀ _α : integral_section_main Φ β r, Real.log integral_fixed_point_structure + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    linarith [hS.2.2.2.1, Real.log_le_log q_pos_3 prime_le_pb]
  have hnm : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hR.card_le (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have hE := sieve_equidistribution.secondary_sieve_bound (Φ := Φ × Fin (r + 1)) (r := ceiling_step_count β r) (Q := fun _ => integral_fixed_point_structure) (Q' := fun _ => Q) hT
    (some (three_point_finset i)) boolean_component_weight (2 * r : ℝ≥0) ((total_step_count β r : ℝ≥0)⁻¹) hρ h_approx_field hQ' nonvanishing_log_representation hnm
  have hn1 := sieve_equidistribution.transform_preserves_approximation (q' := fun _ : integral_section_main Φ β r => Q) (some (three_point_finset i)) (2 * r : ℝ≥0) box_extension_bound
  have hn2 := matrix_word_data.corner_distance_structure.smul ((total_step_count β r : ℝ≥0)⁻¹) hn1
  have sqrt_card_le : Real.sqrt (Fintype.card (integral_section_main Φ β r)) ≤ sc.T ^ (1 / 200000 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hR.card_le
    rw [Real.sqrt_eq_rpow (sc.T ^ (1 / 100000 : ℝ)), ← Real.rpow_mul valuation_subring_integral] at h1
    calc Real.sqrt (Fintype.card (integral_section_main Φ β r)) ≤ sc.T ^ ((1 / 100000 : ℝ) * (1 / 2)) := h1
      _ = sc.T ^ (1 / 200000 : ℝ) := by norm_num
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt (Fintype.card (integral_section_main Φ β r))
        ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T ^ (1 / 200000 : ℝ) :=
          mul_le_mul_of_nonneg_left sqrt_card_le (Real.rpow_nonneg valuation_subring_integral _)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 200000) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have left_cancellation_x : (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 *
      Real.sqrt (Fintype.card (integral_section_main Φ β r))) = zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    field_simp
  intro X hX
  obtain ⟨u, hu, hdu⟩ := hE X hX
  refine ⟨u, hu, ?_⟩
  have hd := hn2 X hX
  rw [left_cancellation_x] at hd
  calc dist u ((half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset i)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
      ≤ dist u ((approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹) (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset i)) (2 * r : ℝ≥0)
          (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field))).Y X) +
        dist ((approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹) (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => Q) (some (three_point_finset i)) (2 * r : ℝ≥0)
          (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field))).Y X)
          ((half_sum_def (Φ := Φ) (β := β) (r := r) (some (three_point_finset i)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X) :=
        dist_triangle _ _ _
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 5 := by
        rw [dist_comm] at hd
        exact add_le_add hdu (le_trans hd h_sum_bound_3)
    _ = 2 * zmod_equidistribution_main.sieve_decay_power sc 5 := by ring

end spectral_character_approximation.main_sieve_estimate.structured_bound_constant_existence
