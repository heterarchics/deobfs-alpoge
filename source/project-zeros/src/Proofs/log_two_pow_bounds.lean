module

public import Proofs.diophantine_sieve_data
public import Proofs.bounded_approximation_decay
public import Proofs.root_monotonicity_diophantine
public import Proofs.free_lattice_independence
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.log_two_pow_bounds

theorem log_two_pow (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  exact Real.log_pow 2 k

theorem two_pow_bound_via_log {T : ℝ} (hT : 0 < T) {a b n k : ℕ} (hab : a + 2 * n ≤ b)
    (hk : (k : ℝ) * Real.log T ≤ n) : ((2 ^ a : ℕ) : ℝ) * T ^ k ≤ ((2 ^ b : ℕ) : ℝ) := by
  have linear_le_tower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.log_le_log_iff (pow_pos hT k) (by positivity : (0 : ℝ) < 2 ^ (2 * n)), Real.log_pow,
      Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left linear_le_tower hn]
  push_cast
  calc (2 : ℝ) ^ a * T ^ k ≤ 2 ^ a * 2 ^ (2 * n) := by gcongr
    _ = 2 ^ (a + 2 * n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem upper_bound_log_two_pow_bounds {T Θ t τ : ℝ} (hΘ : 1 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ 4 ≤ T) (height_of_finite_family_nonneg : 0 ≤ t) (htT : t ≤ T)
    (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ Θ ^ 4 * (T ^ 4)⁻¹) : additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h τ t ≤ 2 * T⁻¹ := by
  have hT : 1 ≤ T := le_trans (one_le_pow₀ hΘ) h_scaled_bound_le_threshold
  have valuation_subring_integral : 0 < T := by linarith
  have type_nonempty : T ≠ 0 := valuation_subring_integral.ne'
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have ha : 0 < T / Θ := div_pos valuation_subring_integral h_cast_nonneg_4
  have h1 : τ ≤ ((T / Θ) ^ 4)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    exact hτ
  have im_lower_bound_relaxation : τ ^ ((3 : ℝ) / 4) ≤ ((T / Θ) ^ 3)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (((T / Θ) ^ 4)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow g_nonzero_tau h1 (by norm_num)
      _ = ((T / Θ) ^ 3)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (T / Θ) 4, ← Real.rpow_mul ha.le,
          show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ((T / Θ) ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_le_iff₀ (by positivity)]
    have e1 : (T ^ 2)⁻¹ * T ^ 3 = T := by
      field_simp
    rw [e1]
    nlinarith [pow_le_pow_right₀ hΘ (show 3 ≤ 4 by norm_num)]
  have h3 : τ * t ≤ (T ^ 2)⁻¹ := by
    calc τ * t ≤ Θ ^ 4 * (T ^ 4)⁻¹ * T := mul_le_mul hτ htT height_of_finite_family_nonneg (by positivity)
      _ ≤ T * (T ^ 4)⁻¹ * T := by gcongr
      _ = (T ^ 2)⁻¹ := by
        field_simp
  have h4 : 3 * τ ^ ((3 : ℝ) / 4) + τ * t ≤ (2 * T⁻¹) ^ 2 := by
    have e2 : (2 * T⁻¹) ^ 2 = 4 * (T ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]
      norm_num
    rw [e2]
    linarith
  unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * t) ≤ Real.sqrt ((2 * T⁻¹) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 * T⁻¹ := Real.sqrt_sq (by positivity)

theorem monotone_in_k_log_two_pow_bounds {sc : additive_combinatorics_sieve.sieve_parameter_context} {k : ℕ} (hk : k ≤ 9) : zmod_equidistribution_main.sieve_decay_power sc k ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
  unfold zmod_equidistribution_main.sieve_decay_power
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.sc_T_lower_bound])
  rw [neg_le_neg_iff]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.log_two_pow_bounds

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair
set_option maxHeartbeats 800000 in
theorem main_approximation_existence_diophantine_sieve_existence (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ : ℤ} {σ : Type} [Fintype σ]
      [DecidableEq σ] [Nonempty σ] {K P' P : σ → grid_function_type} {e ex e₂ e₃ : ℕ} {D R o ε U δ δ₁ : ℝ}
      (θ : ℝ≥0) (u : approximation_data_field_sieve_construction w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (2 * Fintype.card σ) → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ witt_vector_root_data →
    m ≤ sc.n → (∀ α, (K α).valid_encoding_structure_conditional_midpoint_protocol m k₀ (log_two_over_eta_ceil η)) → (∀ α, (P' α).valid_encoding_structure_conditional_midpoint_protocol m k₀ (log_two_over_eta_ceil η)) →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ (log_two_over_eta_ceil η)) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → (e : ℝ) * Real.log 2 ≤ witt_vector_root_data →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
    3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → ex + 2 * sc.n ≤ e → e₂ + 2 * sc.n ≤ e →
    e₃ + 4 * sc.n ≤ ex → e₃ + 4 * sc.n ≤ e₂ → m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₃ * Real.log 2 →
    (∀ J : ∀ α, w.field_sieve_data sc (2 ^ e) (approx_bound_fn h η K α),
      corner_distance_structure u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card σ))) →
    shift_invariance_bounds u R D o → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η K) u (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (2 ^ e₂) (approx_bound_fn h η P' α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card σ))) →
    valuation_ordering_property u (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹ →
    Nonempty (sigma_sieve_data w sc h η σ θ K P e ex e₃ (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)
      (sc.T ^ (1 / 1000 : ℝ)) 22 (sc.T)⁻¹ (3 * sc.n * Real.log sc.Y) (U - Θ) (2 * δ + η) (2 * δ₁ + η)) := by
  obtain ⟨cs, hsa⟩ := main_combination_theorem_main_sieve_estimate
  obtain ⟨h_lower_bound_17, hF⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence (cs + 1000)
  obtain ⟨asymptotic_bound_2, witness_8, hsup⟩ := existence_of_bounded_approximation_with_exponential_decay hH
  refine ⟨max h_lower_bound_17 asymptotic_bound_2, max witness_8 (cs + 1000), fun ce hce => ?_⟩
  obtain ⟨cf, hcf⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨curry_pair, hcu⟩ := hsup ce (le_of_max_le_right hce)
  refine ⟨cf + curry_pair + (cs + 1000), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η m k₀ σ _ _ _ K P' P e ex e₂ e₃ D R o ε U δ δ₁ θ u hx hst hk₀ hX hm hK hP' hP
    h_theta_le_bound_2 h_theta_bound_3 hKP h_witness_39 extension_defect threshold_bound_indexing_construction r_nonneg hR hD0 hD h_o_nonneg ho he h_delta_nonneg_3 hδ delta_sum_nonneg hδ₁ hε0 hε hlo hex he₂ h_coeff_height_bound_2 coeff_height_bound coeff_complex_height_bound
    box_extension_bound log_height_rational_bound h_valuation_iff bound_monotone_exponent infimum_related_value
  obtain ⟨h_omega_tends_zero, coroot_commutes_with_other_e, -, -, -, -, h_matrix_eq, c_plus_8_le_c, h_poly_ineq, height_product_bound⟩ :=
    hcf hx (partial_rref_form.mono hx (by omega) (le_max_right _ _) le_rfl hst)
  have box_theta_result := partial_rref_form.mono (c' := curry_pair) (C₀' := witness_8) hx (by omega) (le_max_left _ _) le_rfl hst
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans height_product_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have l_pos : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hlh : ((cs + 1000 : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) height_product_bound
  push_cast at hlh
  have h_log_bound_51 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' valuation_subring_integral.ne'
  have h_log_bound_12 : 0 ≤ Real.log h := Real.log_nonneg norm_le_one_2
  have h_log_bound_151 : Real.log (h * sc.T) ≤ Θ := hst.step.hT
  have decomp_vanishing : (0 : ℝ) ≤ cs := Nat.cast_nonneg cs
  have log_sum_le_theta : Real.log h + Real.log sc.T ≤ Θ := h_log_bound_51 ▸ h_log_bound_151
  have h_log_neg_2 : 1000 * Real.log sc.T ≤ Θ := by linarith [mul_nonneg decomp_vanishing l_pos]
  have scaled_bound_lower : ((cs : ℝ) + 1000) * Real.log sc.T ≤ sc.n := by
    have hc := hst.log_bound_31
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_log_bound_51]; linarith
    have h2 : 0 ≤ Real.log (h * sc.T) := by linarith
    push_cast at hc
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs + 1000),
      mul_nonneg (by positivity : (0 : ℝ) ≤ cf + curry_pair) h2]
  have ten_n_le_u : ((10 : ℕ) : ℝ) * Real.log sc.T ≤ sc.n := by push_cast; linarith [mul_nonneg decomp_vanishing l_pos]
  have log_bound_18 : (cs : ℝ) * Real.log sc.T ≤ sc.n := by linarith
  have theta_pow_four_pos : Θ ^ (cs + 1000) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_poly_ineq.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have height_of_finite_family_nonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have theta_cube_bound : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans theta_pow_four_pos
  have h_theta_pow_le_t : Θ ^ 4 ≤ sc.T := ((pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans theta_pow_four_pos).trans htT
  have theta_cubed_le_t : Θ ^ 3 ≤ sc.T := theta_cube_bound.trans htT
  have mf_height_exponent_bound : 100 * Θ ≤ Θ ^ 2 := by linarith [mul_le_mul_of_nonneg_right h_theta_ge_100 h_cast_nonneg_4.le]
  have theta_cubed_bound : 100 * Θ ^ 2 ≤ Θ ^ 3 := by linarith [mul_le_mul_of_nonneg_right h_theta_ge_100 (sq_nonneg Θ)]
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by linarith
  have h_cc_nonzero : 0 < η := hst.step.coeff_at_shifted_index
  have h_inv_eta_le_theta : Θ⁻¹ ≤ η := (inv_le_comm₀ h_cc_nonzero h_cast_nonneg_4).mp hst.step.eta
  have h_e_eq_zero : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := Real.rpow_nonneg valuation_subring_integral.le _
  have hE : 100 * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η := by
    have : 100 ≤ Θ ^ (cs + 1000) := h_theta_ge_100.trans (le_self_pow₀ h_defect_lower_bound (by omega))
    linarith [mul_le_mul_of_nonneg_right this h_e_eq_zero]
  have inv_pos_bound : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
  have hTi : 10000 * (sc.T)⁻¹ ≤ η := by
    have : 10000 * (sc.T)⁻¹ ≤ Θ⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ valuation_subring_integral, inv_mul_eq_div, le_div_iff₀ h_cast_nonneg_4]
      linarith
    linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_lattice_norm_bound : 2 * (Fintype.card σ : ℝ) ≤ Θ := by exact_mod_cast hst.step.names
  have mul_le_bound_3 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hst.w_le_theta
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_two_2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have slope_eq_lambda : (0 : ℝ) ≤ (e : ℝ) * Real.log 2 := by positivity
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.step.param_b_n_k_product
  have h_theta_lt_one : (θ : ℝ) ≤ 1 := by exact_mod_cast h_theta_bound_3
  have he'' : sc.e ≤ (sc.T ^ cs)⁻¹ :=
    coroot_commutes_with_other_e.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  have symmetry_instance_2 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  obtain ⟨h_cu_result, -⟩ := hcu hx box_theta_result hk₀ hX hm symmetry_instance_2
  have h_coeff_eq_3 : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (e : ℝ) * Real.log 2 + 1 ≤ 2 * Θ := by linarith
    linarith [mul_le_mul h_lattice_norm_bound h1 (by positivity) h_cast_nonneg_4.le]
  have h_lt_p : 3 * sc.n * Real.log sc.Y + 30 * Real.log sc.T ≤ U := by linarith
  have h_log_bound_25 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := fun _ => by
    rw [log_two_pow_bounds.log_two_pow]; linarith
  have one_le_log_bound : (1 : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := by linarith
  have h_log_upper_bound_2 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    rw [log_two_pow_bounds.log_two_pow]; linarith
  have log_bound_for_all : ∀ _α : σ, (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₃ : ℕ) : ℝ) :=
    fun _ => by rw [log_two_pow_bounds.log_two_pow]; exact coeff_complex_height_bound
  have h_bound_64 : ∀ _α : σ, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    log_two_pow_bounds.two_pow_bound_via_log valuation_subring_integral hex ten_n_le_u
  have h_power_inequality : ∀ _α : σ, ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    log_two_pow_bounds.two_pow_bound_via_log valuation_subring_integral he₂ ten_n_le_u
  have h_sym_2 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ex : ℕ) : ℝ) := fun _ =>
    log_two_pow_bounds.two_pow_bound_via_log valuation_subring_integral (by omega) ten_n_le_u
  have h_kronecker_idx : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e₂ : ℕ) : ℝ) := fun _ =>
    log_two_pow_bounds.two_pow_bound_via_log valuation_subring_integral (by omega) ten_n_le_u
  have h_pow_two_bound : ∀ _α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ cs ≤ ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) := fun _ =>
    log_two_pow_bounds.two_pow_bound_via_log valuation_subring_integral le_rfl log_bound_18
  have hc0 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr valuation_subring_integral
  have h_linear_comb_lt : ∀ _α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := fun _ => by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have h_log_bound_65 : ∀ _α : σ, Real.log ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    have hc1 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
      have := Nat.ceil_lt_add_one valuation_subring_integral.le
      linarith
    have hlc : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) valuation_subring_integral.ne']
      exact Real.log_le_log hc0 hc1
    push_cast
    rw [Real.log_mul (by positivity) (pow_pos hc0 10).ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_log_bound_55 : ∀ _α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ e : ℕ) : ℝ) := fun _ => by
    rw [log_two_pow_bounds.log_two_pow]; exact hlo
  have ex_log_two_le_e_log_two : (ex : ℝ) ≤ e := by exact_mod_cast (show ex ≤ e by omega)
  have h_log_two_mul_le : (ex : ℝ) * Real.log 2 ≤ (e : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right ex_log_two_le_e_log_two linear_le_tower.le
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hNe : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ := mul_le_mul h_lattice_norm_bound mul_le_bound_3 slope_eq_lambda h_cast_nonneg_4.le
  have symmetry_instance : ∑ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [log_two_pow_bounds.log_two_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg valuation_bound_submodule_2 slope_eq_lambda]
  have f32 : ∑ _α : σ, Real.log ((2 ^ ex : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [log_two_pow_bounds.log_two_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg valuation_bound_submodule_2 slope_eq_lambda, mul_le_mul_of_nonneg_left h_log_two_mul_le valuation_bound_submodule_2]
  have log_prod_bound : Real.log ((∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) * ∏ _α : σ, ((2 ^ ex : ℕ) : ℝ)) ≤ Θ ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_two_pow_bounds.log_two_pow,
      log_two_pow_bounds.log_two_pow]
    linarith [mul_le_mul_of_nonneg_left h_log_two_mul_le valuation_bound_submodule_2]
  have hrange : R + 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) + 20 ≤ Θ ^ 3 := by
    have hlg : Real.log (Θ / (sc.T)⁻¹) = Real.log Θ + Real.log sc.T := by
      rw [div_inv_eq_mul, Real.log_mul h_cast_nonneg_4.ne' valuation_subring_integral.ne']
    have h_log_le_theta_3 : Real.log Θ ≤ Real.log sc.T := Real.log_le_log h_cast_nonneg_4 h_scaled_bound_le_threshold
    have h_log_theta_nonneg : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
    have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
    have hA : ((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 3 * (1 + Θ / 500) := by
      rw [hlg]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hB : 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 200 * Θ * (3 * (1 + Θ / 500)) := by
      calc 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹))
          = 200 * Θ * (((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹))) := by ring
        _ ≤ 200 * Θ * (3 * (1 + Θ / 500)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have d_le_h_t_sq : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have valuation_power_ratio_2 : (10 : ℝ) ^ 6 ≤ sc.T := by linarith
    have exp_lower_bound : 10 ^ 4 * Θ ≤ sc.T := by linarith
    have iterated_tower_bounds_2 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by linarith [mul_le_mul valuation_power_ratio_2 exp_lower_bound (by positivity) valuation_subring_integral.le]
    linarith [mul_le_mul_of_nonneg_left iterated_tower_bounds_2 height_bound_with_discriminant_height_and_lattice_definitions.le]
  have hp2 : ∀ k : ℕ, NeZero (2 ^ k) := fun k => ⟨by positivity⟩
  have h_log_height_nonneg_2 : NeZero (2 ^ e * ⌈sc.T⌉₊ ^ 10) :=
    ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by positivity) (pow_pos (Nat.ceil_pos.mpr valuation_subring_integral) _))⟩
  obtain ⟨st, hy, h_frame_cond, h_vanishes⟩ := hsa (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
    (z := (e : ℝ) * Real.log 2 + 1) (σ := σ) (K := K) (P' := P') (P := P)
    (q := fun _ => 2 ^ e) (qx := fun _ => 2 ^ ex) (q₁ := fun _ => 2 ^ e₂) (q₁' := fun _ => 2 ^ (e₃ + 2 * sc.n))
    (q₃ := fun _ => 2 ^ e₃) (Q := fun _ => 2 ^ e * ⌈sc.T⌉₊ ^ 10) (R := R) (D := D) (o := o) (ε := ε) (δ := δ)
    (δ₁ := δ₁) (S := sc.T ^ (1 / 1000 : ℝ)) (Λ := 2) (e₀ := (sc.T)⁻¹) (diophantine_approximation_data_diophantine_homogeneous_fraction := h * sc.T ^ 2) (S₁ := sc.T)
    (radius_val := (sc.T)⁻¹) (s := Θ) θ u h_omega_tends_zero he'' h_cu_result hK hP' hP h_theta_le_bound_2 h_theta_bound_3 hKP h_witness_39 h_coeff_eq_3 symmetry_instance_2 h_lt_p h_log_bound_25 one_le_log_bound h_log_upper_bound_2 log_bound_for_all
    h_bound_64 h_power_inequality h_sym_2 h_kronecker_idx h_pow_two_bound h_linear_comb_lt h_log_bound_65 box_extension_bound h_log_bound_55 log_height_rational_bound h_valuation_iff bound_monotone_exponent infimum_related_value symmetry_instance f32 h_matrix_eq h_defect_lower_bound h_scaled_bound_le_threshold log_prod_bound (hR.trans h_scaled_bound_le_threshold)
    (hrange.trans theta_cubed_le_t) d_le_h_t_sq
  have h_derivative_extension : D + 20 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
      rw [Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' (by positivity), Real.log_pow]
      push_cast
      linarith
    have h_last_bound_3 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le norm_le_one_2 (one_le_pow₀ analytic_approx))
    have z_sub_x_ne_zero : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega)).trans height_product_bound
    have h7 : 40 * sc.T ^ 7 ≤ sc.T ^ 8 := by
      have := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ sc.T by linarith) (pow_pos valuation_subring_integral 7).le
      linarith [this]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 20 * sc.T ^ 6),
      mul_le_mul_of_nonneg_left h_scaled_bound_le_threshold (by positivity : (0 : ℝ) ≤ 40 * sc.T ^ 6)]
  have h_support_finite_8 : o + (20 + 4 * (θ : ℝ)) * (sc.T)⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h1 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * (sc.T)⁻¹ := by
      rw [show (-(9 / 10 : ℝ)) = 1 / 10 + (-1) by norm_num, Real.rpow_add valuation_subring_integral, Real.rpow_neg_one]
    have h2 : Θ ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 / 10 by norm_num)
      linarith
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right h2 inv_pos_bound,
      mul_le_mul_of_nonneg_right (show 20 + 4 * (θ : ℝ) ≤ Θ by linarith) inv_pos_bound]
  have h_separation_3 : ε + zmod_equidistribution_main.sieve_decay_level3 sc ≤ ε + η := by
    have := log_two_pow_bounds.monotone_in_k_log_two_pow_bounds (sc := sc) (k := 3) (by norm_num)
    unfold zmod_equidistribution_main.sieve_decay_level3
    linarith
  obtain ⟨st', hy'⟩ := approximation_data_admissible_function_sieve.mono h_derivative_extension hrange h_support_finite_8 h_separation_3 st
  have hr0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hr1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  refine ⟨⟨st', ?_, ?_, ?_⟩⟩
  · rw [hy', hy]
    exact matrix_word_data.pullback_predicate_height_bounds _ (matrix_word_data.monotone_predicate_height_bounds_3 (zmod_equidistribution_main.smoothness_bound_preserved_under_modification h_theta_bound_3 infimum_related_value symmetry_instance f32) (by norm_num) le_rfl)
  · intro measurability_and_transfer _ h_top_le_preimage log_p_le_bound J
    rw [hy']
    refine matrix_word_data.le_monotone_in_delta (h_frame_cond measurability_and_transfer h_top_le_preimage (fun i => ⟨(log_p_le_bound i).1, (log_p_le_bound i).2.trans (by linarith)⟩) J) ?_
    rw [Fintype.card_sum]
    push_cast
    have hs : Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ) ≤ 3 / 2 * Real.sqrt (Fintype.card σ) := by
      rw [show (3 / 2 : ℝ) * Real.sqrt (Fintype.card σ) = Real.sqrt ((3 / 2) ^ 2 * Fintype.card σ) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h4 := log_two_pow_bounds.monotone_in_k_log_two_pow_bounds (sc := sc) (k := 4) (by norm_num)
    have h_bound_86 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := Real.rpow_nonneg valuation_subring_integral.le _
    calc (δ + zmod_equidistribution_main.sieve_decay_power sc 4) * Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ)
        ≤ (δ + zmod_equidistribution_main.sieve_decay_power sc 4) * (3 / 2 * Real.sqrt (Fintype.card σ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (2 * δ + η) * Real.sqrt (Fintype.card σ) := by
          linarith [mul_le_mul_of_nonneg_right
            (show 3 / 2 * δ + 3 / 2 * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ 2 * δ + η by linarith) hr0]
  · intro cell_distance_bound hζ
    rw [hy']
    refine matrix_word_data.le_monotone_in_delta (h_vanishes cell_distance_bound hζ) ?_
    have h_card_bound_39 : (Fintype.card σ : ℝ) ≤ Θ ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right h_defect_lower_bound (by positivity : (0 : ℝ) ≤ Θ ^ 3)]
    have cumulative_implication : (0 : ℝ) < sc.T ^ 4 := by positivity
    have from_membership : sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ := by
      refine log_two_pow_bounds.upper_bound_log_two_pow_bounds h_defect_lower_bound h_theta_pow_le_t height_of_finite_family_nonneg htT (by positivity) ?_
      calc (sc.T ^ 9)⁻¹ ≤ (sc.T ^ 4)⁻¹ := inv_anti₀ cumulative_implication (pow_le_pow_right₀ analytic_approx (by norm_num))
        _ ≤ Θ ^ 4 * (sc.T ^ 4)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_defect_lower_bound)
    have transfer_prop_a : sqrt_three_tau_power_plus_tau_h ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ :=
      log_two_pow_bounds.upper_bound_log_two_pow_bounds h_defect_lower_bound h_theta_pow_le_t height_of_finite_family_nonneg htT (by positivity)
        (mul_le_mul_of_nonneg_right h_card_bound_39 (by positivity))
    have h3 := log_two_pow_bounds.monotone_in_k_log_two_pow_bounds (sc := sc) (k := 3) (by norm_num)
    have h2 := log_two_pow_bounds.monotone_in_k_log_two_pow_bounds (sc := sc) (k := 2) (by norm_num)
    have t_pow_bound_2 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := Real.rpow_nonneg valuation_subring_integral.le _
    linarith [mul_le_mul_of_nonneg_right h3 hr0, mul_le_mul_of_nonneg_right h2 hr0,
      mul_le_mul_of_nonneg_left hr1 h_e_eq_zero, mul_le_mul_of_nonneg_left hr1 inv_pos_bound,
      mul_le_mul_of_nonneg_right (show 55 * (sc.T)⁻¹ + 8 * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η by linarith) hr0]

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
