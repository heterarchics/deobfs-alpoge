module
public import Proofs.bounded_ideal_field_sieve
public import Proofs.entropy_error_term_bounds
public import Proofs.diophantine_tau_bounds
public import Proofs.modular_approximation_bounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def floor_scaled_power_field_sieve_construction (Y : ℕ) (S : ℝ) : ℕ := ⌊w.root_threshold Y * S⁻¹ ^ 200⌋₊

def error_bound_expression_field_sieve_construction (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.supported_by_K_only ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

def log_weighted_bound_field_sieve_construction (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * sqrt_three_tau_power_plus_tau_h (w.error_bound_expression_field_sieve_construction S P n Y N') (2 * Real.log ((Y : ℝ) * w.scaled_count Y N') + 2)

def normalized_cardinality_ratio (Y : ℕ) (S : ℝ) : ℝ :=
  (Fintype.card w.D : ℝ) * w.supported_by_K_only * S⁻¹ ^ 300 * w.root_threshold Y / w.floor_scaled_power_field_sieve_construction Y S

set_option maxHeartbeats 800000 in
theorem main_parametric_estimate {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.supported_by_K_only ^ 10 ≤ S)
    (hc1 : 100 ≤ w.supported_by_K_only) (moller_column_decomposition : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (h_diag : Y < P)
    (p_le_y_bound : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.scaled_count Y N')) + 1 ≤ S) ∧
    (1 ≤ w.floor_scaled_power_field_sieve_construction Y S ∧ k ≤ w.floor_scaled_power_field_sieve_construction Y S ∧ 2 * w.floor_scaled_power_field_sieve_construction Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S ≤ w.root_threshold Y ∧ (2 * w.supported_by_K_only ^ 3 * w.floor_scaled_power_field_sieve_construction Y S) ^ Fintype.card w.D < P ∧ 2 * w.supported_by_K_only * w.root_threshold Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' ∧ parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' ≤ 1 / 8 ∧
      parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.error_bound_expression_field_sieve_construction S P n Y N' ∧ w.error_bound_expression_field_sieve_construction S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.log_weighted_bound_field_sieve_construction S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (parameter_constraints_construction_threshold_bounds_2.entropy_sqrt_bound S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.log_weighted_bound_field_sieve_construction S P n Y N' + parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.normalized_cardinality_ratio Y S ∧ w.normalized_cardinality_ratio Y S ≤ S⁻¹ ^ 30) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.normalized_cardinality_ratio Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.floor_scaled_power_field_sieve_construction Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.floor_scaled_power_field_sieve_construction Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have d_n_times_sum_squared_plus_one : w.floor_scaled_power_field_sieve_construction Y S = ⌊w.root_threshold Y * S⁻¹ ^ 200⌋₊ := rfl
  have h_ring_witness : w.error_bound_expression_field_sieve_construction S P n Y N' = 4 * parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.supported_by_K_only ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.log_weighted_bound_field_sieve_construction S P n Y N' = 2 * Real.sqrt (3 * w.error_bound_expression_field_sieve_construction S P n Y N' ^ ((3 : ℝ) / 4) +
      w.error_bound_expression_field_sieve_construction S P n Y N' * (2 * Real.log ((Y : ℝ) * w.scaled_count Y N') + 2)) := rfl
  have derivative_bound : w.normalized_cardinality_ratio Y S = (Fintype.card w.D : ℝ) * w.supported_by_K_only * S⁻¹ ^ 300 * w.root_threshold Y / w.floor_scaled_power_field_sieve_construction Y S := rfl
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : w.scaled_count Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have sc_inv_t_pow_a : w.root_threshold Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by unfold main_construction_data_additive_combinatorics_sieve.root_threshold; rw [one_div]
  generalize w.log_weighted_bound_field_sieve_construction S P n Y N' = η at *
  generalize w.normalized_cardinality_ratio Y S = ζ at *
  generalize w.error_bound_expression_field_sieve_construction S P n Y N' = τ at *
  generalize w.floor_scaled_power_field_sieve_construction Y S = H at *
  generalize w.scaled_count Y N' = M at *
  generalize w.root_threshold Y = r at *
  generalize w.supported_by_K_only = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have moller_character_formula : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_det_ne_zero_4 : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have main_implication : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have from_membership : (1 : ℝ) ≤ k := by linarith
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have iterate_lower_bound : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le from_membership height_eq_one_when_in_ring
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ iterate_lower_bound (by omega)).trans hY
  have forall_k_prop : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hSd
  have h_bound_p : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    p_le_y_bound.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ iterate_lower_bound) hY'
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have h_log_nonneg_59 : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg integral_valued_implies_bounded_denominator
  have h_l_eq_q : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left h_log_nonneg_59 moller_character_formula) hlq
  obtain ⟨⟨q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness, -⟩, -, ⟨pullback_linear_x, h_g_bound_4, -, h_anon⟩, ⟨witness_tuple_2, h_aux, root_multiplicity_bound, w_val_3, last_component, -, -⟩,
    ⟨h_bound_45, -, h_constraint_bound, h_bound_39⟩, -, -⟩ := parameter_constraints_construction_threshold_bounds_2.main_multiconstraint_bound hS ht' hk' hY' h_diag h_bound_p hq h_l_eq_q
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at forall_k_prop h_bound_p last_component h_bound_45 h_constraint_bound h_bound_39 d_n_times_sum_squared_plus_one h_ring_witness derivative_bound ⊢
  have cover_by_balls : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, cover_by_balls, one_pow, one_mul]
  have boundary_chain_succ : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have bound_monotone_exponent : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have unit_factorization_cond : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have imag_lower_bound : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have h_sum_in_span : (d : ℝ) ≤ S := hd.trans imag_lower_bound
  obtain ⟨⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, choice_complex_product_le, poly_struct_invariance, le_two_pow_T⟩, one_le_h, l_maps_to_zero, h_reduce_2, hr0, h_power_le_y⟩ :=
    diophantine_approximation_bounds_4.at_power hS hu hc hc1 moller_column_decomposition ht hk hY h_diag sc_inv_t_pow_a d_n_times_sum_squared_plus_one
  have log_height_nonneg : (0 : ℝ) < Y := by linarith
  have power_eq_one : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have h_pow_four_eq : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, power_eq_one, mul_one]
  have h_bound_110 := mul_le_mul_of_nonneg_right l_maps_to_zero (pow_nonneg hu0.le 800)
  have evals_vanish : (Y : ℝ) < P := by exact_mod_cast h_diag
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [unit_factorization_cond 300]) log_height_nonneg.le
    linarith
  have fin_succ_lt : (1 : ℝ) ≤ 2 * Y := by linarith
  have zero_character_bounded_denominator : (0 : ℝ) < (Y : ℝ) * N' := by linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq; rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' log_height_nonneg
  have h_y_inequality : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ h_r_bound_le_qy (show 5 ≠ 0 by norm_num); linarith
  have h_size_bound : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have h_one_le_pow_23 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ fin_succ_lt
  have h_find_spec : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have valuation_bound_submodule_2 : (0 : ℝ) < N' := by
    have := le_trans (le_mul_of_one_le_left (by positivity) h_one_le_pow_23) hN; linarith
  have h_det_is_unit_2 : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right h_power_le_y (pow_nonneg hu0.le 1000)
    linarith
  have galois_hom_nonneg : parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' ≤ u ^ 1000 := by
    unfold parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime
    rw [div_le_iff₀ valuation_bound_submodule_2]
    have e2 := mul_le_mul h_y_inequality h_find_spec (by positivity) (by positivity)
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) h_det_is_unit_2
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have implies_euclidean_plane : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    rw [div_le_iff₀ zero_character_bounded_denominator]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul h_find_spec (by linarith) (by positivity) (by positivity)
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left h_det_is_unit_2 valuation_bound_submodule_2.le
    linarith
  have place_log_norm_bound : Y * M ≤ (Y * N') ^ d := by rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds]; exact Nat.mul_div_le _ _
  have h_log_nonneg_16 : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    have hc' : (Y : ℝ) * M ≤ ((Y : ℝ) * N') ^ d := by exact_mod_cast place_log_norm_bound
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · calc Real.log ((Y : ℝ) * M) ≤ Real.log (((Y : ℝ) * N') ^ d) := Real.log_le_log hpos hc'
        _ = d * Real.log ((Y : ℝ) * N') := Real.log_pow _ _
        _ ≤ S / 2 := hlq
  obtain ⟨g_nonzero_tau, tau_le_pow, hη⟩ := diophantine_approximation_bounds_4.tau_eta_upper_bounds hS hu hc hc1 hd root_multiplicity_bound galois_hom_nonneg (by positivity) implies_euclidean_plane h_log_nonneg_16 h_ring_witness eη
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk'
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht'
  have eigenvalue_ratio : parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound S k ≤ 20 * u ^ 298 := by
    unfold parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have zeta_nonneg : 0 ≤ ζ := by
    rw [derivative_bound]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0)
      (pow_nonneg hu0.le _)) hr0) (Nat.cast_nonneg _)
  have hζ : ζ ≤ u ^ 30 := by
    rw [derivative_bound, div_le_iff₀ (by linarith)]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]; exact mul_le_mul h_sum_in_span imag_lower_bound hc0 hS0.le
    have h_scaled_pow_bound : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 := by
      have := mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le 100)
      have e : S ^ 2 * u ^ 100 = u ^ 98 := key 2 98
      linarith
    have e1 : (d : ℝ) * c * u ^ 300 * r = ((d : ℝ) * c * u ^ 100) * (r * u ^ 200) := by ring
    have e2 := mul_le_mul h_scaled_pow_bound h_reduce_2 (mul_nonneg hr0 (pow_nonneg hu0.le _)) (pow_nonneg hu0.le _)
    have eval_rename_sum_inr_eq_aeval_map := bound_monotone_exponent 31 98 (by norm_num)
    have bounded_rational_projection_from_linear_map : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := aeval_homogeneous_scaling_span_integrality_transcendence 30 1
    have bounded_height_and_index_main_implication : 2 * u ^ 98 * H ≤ u ^ 30 * H :=
      mul_le_mul_of_nonneg_right (by have := pow_pos hu0 30; linarith) (by linarith)
    rw [e1]; linarith
  have k_at_least_three : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have eval_rename_sum_inr_eq_aeval_map : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ from_membership (by norm_num)
    linarith
  have nonlattice_tuple_shift : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      have e1 := bound_monotone_exponent 31 300 (by norm_num)
      have e2 := bound_monotone_exponent 31 800 (by norm_num)
      have eval_rename_sum_inr_eq_aeval_map : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := aeval_homogeneous_scaling_span_integrality_transcendence 30 1
      have bounded_rational_projection_from_linear_map := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have eval_rename_sum_inr_eq_aeval_map : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := aeval_homogeneous_scaling_span_integrality_transcendence 16 10
    have bounded_rational_projection_from_linear_map := pow_pos hu0 16
    have bounded_height_and_index_main_implication : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [bounded_height_and_index_main_implication]
    linarith
  have h_minkowski_growth : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have degree_le_x : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have eval_rename_sum_inr_eq_aeval_map : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ from_membership (by norm_num)
      have bounded_rational_projection_from_linear_map : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ from_membership (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right degree_le_x (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := bound_monotone_exponent 10 798 (by norm_num)
    have eval_rename_sum_inr_eq_aeval_map : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := aeval_homogeneous_scaling_span_integrality_transcendence 8 2
    have bounded_rational_projection_from_linear_map := pow_pos hu0 8
    linarith
  refine ⟨⟨q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness, ?_⟩, ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, choice_complex_product_le, poly_struct_invariance, le_two_pow_T, forall_k_prop⟩, ⟨pullback_linear_x, h_g_bound_4, h_anon⟩,
    ⟨witness_tuple_2, h_aux, root_multiplicity_bound, w_val_3, last_component, g_nonzero_tau, tau_le_pow, ?_⟩, ⟨h_bound_45, ?_, h_constraint_bound, h_bound_39⟩, ⟨zeta_nonneg, hζ⟩, nonlattice_tuple_shift, h_minkowski_growth⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · have e : u ^ 73 ≤ u ^ 70 * (1 / 100) ^ 3 := aeval_homogeneous_scaling_span_integrality_transcendence 70 3; have := pow_pos hu0 70
    linarith
  · have e1 := bound_monotone_exponent 61 73 (by norm_num)
    have e2 := bound_monotone_exponent 61 298 (by norm_num)
    have eval_rename_sum_inr_eq_aeval_map : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := aeval_homogeneous_scaling_span_integrality_transcendence 60 1
    have bounded_height_and_index_main_implication : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have nonzero_weight_existence_main_implication_chains_2 := pow_pos hu0 60
    rw [bounded_height_and_index_main_implication]
    linarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
