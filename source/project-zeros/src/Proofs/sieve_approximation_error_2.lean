module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_weighted_indicator
public import Proofs.sieve_parameters_existence
public import Proofs.monotone_approximability_radius
public import Proofs.sieve_equidistribution_bound
public import Proofs.approximation_bounds_transfer_2
public import Proofs.smooth_number_approx_bound
public import Proofs.sieve_approximation_bounds_5
public import Proofs.predicate_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence.approximation_condition_monotonicity
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem mono_in_e {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : normalization_structure.approximation_condition_sieve_approximation sc τ' y yp e) (he : e ≤ e') : normalization_structure.approximation_condition_sieve_approximation sc τ' y yp e' :=
  fun X hX => prime_weight_structure.weight_exception_sum_bound.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem lower_bound_approximation_condition_monotonicity {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (h_bound_51 : (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    20 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_exp_lower_bound_2 : (27 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h_bound_51 3
    norm_num at this ⊢
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le] at h_exp_lower_bound_2
  have hle : sc.T ^ ((1 / 1000 : ℝ) * ((3 : ℕ) : ℝ)) ≤ sc.T ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have he : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (2 / 3 : ℝ) / sc.T := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [show sc.T ^ (2 / 3 : ℝ) / sc.T = sc.T ^ (2 / 3 : ℝ) * sc.T ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add valuation_subring_integral]
    norm_num
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) valuation_subring_integral.le

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence.approximation_condition_monotonicity

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.sieve_equidistribution.approximation_bounds

theorem main_construction_error_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → parameter_structure_modular_frame_parameters β r sc h_real_value US integral_fixed_point_structure Q →
    ∀ (h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)),
      normalization_structure.approximation_condition_sieve_approximation sc (sc.τ / sc.T) (block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α) (fun P => scaled_vandermonde_construction h η β r k₀ w sc.n (α.2 : ℕ) P)
          (11 * zmod_equidistribution_main.sieve_decay_power sc 6) ∧
        matrix_word_data.shift_invariance_bounds (block_diagonal_matrix_house_bound_infrastructure h η β r k₀ Q h_approx_field α) (sc.G ^ 4) (sc.G ^ 30) (4 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
  obtain ⟨cS, hS⟩ := spectral_character_approximation.main_sieve_estimate.sieve_parameter_existence.ite_equiv
  refine ⟨max 1000 cS, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q _ _ hN hR hSd h_approx_field α
  have hRS := hR.mono (le_max_right 1000 cS)
  obtain ⟨h_bound_51, h_tendsto_2, g_le_t, h_pow_le_17, h_case, h_tail_sum_le_3, h2t, h_e_sq_le_iterate⟩ := hS hN hRS.env hRS.ceiling_step_bound hRS.inv_beta_le_theta
  obtain ⟨bounded_section_degree, h_sd_component_2, h_sd_component, log_two_half, h_y_eq_2⟩ := hSd
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  obtain ⟨intertwining_data_trivial, h_b_eq_2, h_approx_bound, -, -, -⟩ := chain_of_inequalities_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting
  have w_pos_seven : zmod_equidistribution_main.sieve_decay_power sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have h_approx_bound_15 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg valuation_subring_integral.le _
  have root_le_t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have rpow_sum_eq : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 200 := le_trans (le_mul_of_one_le_left h_e_sq_le_iterate root_le_t) intertwining_data_trivial
  have fixed_point_component : (0 : ℝ) < integral_fixed_point_structure := Nat.cast_pos.mpr (NeZero.pos integral_fixed_point_structure)
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hr1 : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ceiling_step_count β r)]
  have h_q_le_fixed : (Q : ℝ) ≤ integral_fixed_point_structure := by
    refine le_trans ?_ bounded_section_degree
    have h4 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
    have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have h1 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this t_plus_s1_ne zero_le_one (by linarith)
      linarith
    nlinarith
  have log_integral_nonneg : 0 ≤ Real.log integral_fixed_point_structure := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne integral_fixed_point_structure))
  have h_log_le_u : Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_ineq_3 : Real.log Q ≤ Real.log integral_fixed_point_structure := Real.log_le_log h_log_height_nonneg_2 h_q_le_fixed
  have h_log_two_nonneg : Real.log integral_fixed_point_structure + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_ineq_q : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · nlinarith
    · nlinarith [sc.tau_positive_2]
  have height_of_finite_family_nonneg : 0 < scaled_product_as_nonneg_real h β r := NNReal.coe_pos.mp (valuation_subring_integral.trans_le h_tendsto_2)
  have h_delta_bound_3 : (0 : ℝ) < total_step_count β r := Nat.cast_pos.mpr (by have := hN.h_r_ge_one_2; unfold total_step_count; omega)
  have h_a_eq_rho_a_prime : 0 ≤ scaled_height h * total_step_count β r := mul_nonneg (by unfold scaled_height; linarith [hN.h_pos]) h_delta_bound_3.le
  have pred_trace : ((scaled_product_as_nonneg_real h β r : ℝ≥0) : ℝ) = scaled_height h * total_step_count β r := Real.coe_toNNReal _ h_a_eq_rho_a_prime
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans (h_tendsto_2.trans g_le_t)
  have cumulative_implication : (4 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1)
  have h_implication : (4 : ℝ) ≤ sc.G := cumulative_implication.trans (h_tendsto_2.trans g_le_t)
  have existence_special_eigenvector : good_point_condition_predicate_height_bounds three_point_finset (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [three_point_finset]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (three_point_finset i) : option_int_type) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [three_point_finset] <;> norm_num
  have log_height_upper_bound_height_bounds_and_monotonicity : (∀ i, (|three_point_finset i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|(0 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|(1 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ⟨fun i => by fin_cases i <;> simp [three_point_finset] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
  have hnm : (Fintype.card (Unit × Fin (ceiling_step_count β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
    have radius_bound_2 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hi : (0 : ℝ) ≤ (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith [h_case, radius_bound_2, hi, hr]
  have h_quotient_prop : (3 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 ≤ integral_fixed_point_structure := by
    refine le_trans ?_ bounded_section_degree
    have im_lower_bound_relaxation : (3 : ℝ) ^ ceiling_step_count β r ≤ 4 ^ ceiling_step_count β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((ceiling_step_count β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    have h := mul_le_mul_of_nonneg_right im_lower_bound_relaxation hp
    calc (3 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10
        = 3 ^ ceiling_step_count β r * (((ceiling_step_count β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := by ring
      _ ≤ 4 ^ ceiling_step_count β r * (((ceiling_step_count β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := h
      _ = 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * (Q : ℝ) := by ring
  have hceil : scaled_height h * total_step_count β r * sc.G ^ 2 ≤ (ceiling_bound_plus_two h β r sc : ℝ) := by
    unfold ceiling_bound_plus_two
    push_cast
    linarith [Nat.le_ceil (scaled_height h * total_step_count β r * sc.G ^ 2)]
  have option_equiv_eq : sc.G ^ 2 ≤ (ceiling_bound_plus_two h β r sc : ℝ) / ((scaled_product_as_nonneg_real h β r : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr height_of_finite_family_nonneg), pred_trace]
    linarith
  have h_smul_collinear : (ceiling_bound_plus_two h β r sc : ℝ) ≤ sc.G ^ 4 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg h_a_eq_rho_a_prime (sq_nonneg sc.G))
    have h_height_bound_8 : scaled_height h * total_step_count β r ≤ sc.G := pred_trace ▸ g_le_t
    have h3 : scaled_height h * total_step_count β r * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_height_bound_8 (sq_nonneg sc.G)
      exact this.trans_eq (by ring)
    have h4 : sc.G ^ 3 + 3 ≤ sc.G ^ 4 := by
      have hg3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
      have h_t_pow : 4 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right h_implication (by positivity)
      have bounded_rational_projection_from_linear_map : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
      linarith
    unfold ceiling_bound_plus_two
    push_cast
    linarith
  have ho : ∀ i : Fin 3, approximable_by_ball (approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q)
      (some (three_point_finset i)) (2 * r : ℝ≥0) (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) fun b : Unit × Fin (ceiling_step_count β r + 1) => h_approx_field (α, b.2))))
      ((ceiling_bound_plus_two h β r sc : ℝ) / ((scaled_product_as_nonneg_real h β r : ℝ≥0) : ℝ)) (zmod_equidistribution_main.sieve_decay_power sc 5) := fun i =>
    monotone_approximability_radius.bounded_coeff_monotone_increasing (sieve_equidistribution.secondary_sieve_bound eval2_homogeneous_scaling_compatible_embedding_lifting (some (three_point_finset i)) (hnd i) (2 * r : ℝ≥0)
      ((total_step_count β r : ℝ≥0)⁻¹) h_case (fun b : Unit × Fin (ceiling_step_count β r + 1) => h_approx_field (α, b.2)) (Q' := fun _ => Q)
      (fun _ => h_ineq_q) (fun _ => h_log_two_nonneg) hnm) option_equiv_eq
  have h_xi_in_s := sieve_equidistribution.main_equidistribution_bound_sieve_equidistribution (k := 3) eval2_homogeneous_scaling_compatible_embedding_lifting coefficient_vector_injective le_rfl (by push_cast; linarith) existence_special_eigenvector log_height_upper_bound_height_bounds_and_monotonicity
    (scaled_product_as_nonneg_real h β r) h_tendsto_2 g_le_t (ceiling_bound_plus_two h β r sc) h_smul_collinear h_pow_le_17 (fun i => some (three_point_finset i)) hnd
    (fun _ => (total_step_count β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => h_case)
    (g := fun _ b => matrix_to_function_main_approximation_existence h η β r k₀ (α.2 : ℕ) (b.2 : ℕ)) (fun _ b => (h_approx_field (α, b.2)).iterative_join)
    (fun _ b => (h_approx_field (α, b.2)).le_one) hnm (Q := fun _ _ => integral_fixed_point_structure) (fun _ _ => h_log_le_u) (Q' := fun _ => Q)
    (fun _ b => h_approx_field (α, b.2)) (fun _ _ _ => h_quotient_prop) (fun _ => h_ineq_q) (o := zmod_equidistribution_main.sieve_decay_power sc 5) ho
  have h_xi_in_r := main_construction_bound_approximation_bounds_3 eval2_homogeneous_scaling_compatible_embedding_lifting coefficient_vector_injective le_rfl (by push_cast; linarith) existence_special_eigenvector log_height_upper_bound_height_bounds_and_monotonicity (scaled_product_as_nonneg_real h β r) h_tendsto_2 g_le_t
    (ceiling_bound_plus_two h β r sc) h_smul_collinear _ ho fun i => smooth_number_approximation_bound eval2_homogeneous_scaling_compatible_embedding_lifting (some (three_point_finset i)) (hnd i) ((total_step_count β r : ℝ≥0)⁻¹)
      (2 * r : ℝ≥0) h_case (fun b : Unit × Fin (ceiling_step_count β r + 1) => h_approx_field (α, b.2)) (Q' := fun _ => Q) (fun _ _ => h_quotient_prop)
      (fun _ => h_ineq_q) (fun _ => h_log_le_u) hnm
  have he1 := approximation_condition_monotonicity.lower_bound_approximation_condition_monotonicity eval2_homogeneous_scaling_compatible_embedding_lifting h_bound_51
  refine ⟨approximation_condition_monotonicity.mono_in_e h_xi_in_s ?_, matrix_word_data.predicate_monotone_upper_predicate_height_bounds h_xi_in_r le_rfl le_rfl ?_⟩
  · linarith
  · linarith

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence
