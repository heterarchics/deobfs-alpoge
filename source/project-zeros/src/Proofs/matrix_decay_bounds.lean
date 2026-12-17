module
public import Proofs.lattice_encoding_bounds
public import Proofs.step_matrix_transform
public import Proofs.coefficient_lattice_bounds
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.predicate_log_transfer
public import Proofs.sieve_truncation_bounds
public import Proofs.lwe_rounding_error_bound
public import Proofs.zmod_equidistribution_projection
public import Proofs.sieve_gauss_sum_distance
public import Proofs.admissible_function_sieve
public import Proofs.polytope_approximation_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.large_sieve_decoupling.monotone_map_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter spectral_character_approximation.Base

theorem monotone_map_preserves_property_monotone_matrix_decay_bounds {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (rational_in_zmultiples_implies_zero : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, house_zero_eq_zero_house_function_and_theta_polynomials, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [house_zero_eq_zero_house_function_and_theta_polynomials j k hj, rational_in_zmultiples_implies_zero], fun j k kernel_nonzero_2 => hsupp j k ?_⟩
  intro h0
  apply kernel_nonzero_2
  simp only [h0, rational_in_zmultiples_implies_zero]

theorem monotone_map_commutes_with_transform (P : grid_function_type) (f : ℝ≥0 → ℝ≥0) (rational_in_zmultiples_implies_zero : f 0 = 0) (h η : ℝ) :
    grid_function_type.iterative_join (fun j k => f (P j k)) h η = fun j μ => f (P.iterative_join h η j μ) := by
  funext j μ
  unfold grid_function_type.iterative_join
  split_ifs <;> simp [rational_in_zmultiples_implies_zero]

theorem log_bound_for_large_S {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have ten_le_t : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have nonvanishing_log_representation : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) ten_le_t)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right ten_le_t ht
  linarith

theorem half_z_le_one {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem weighted_inequality {sc : sieve_parameter_context} (analytic_approx : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * zmod_equidistribution_main.sieve_decay_power sc 4 + 11 * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
  have valuation_subring_integral : 0 < sc.T := by linarith
  have bounded_rational_projection_from_linear_map : zmod_equidistribution_main.sieve_decay_power sc 4 = zmod_equidistribution_main.sieve_decay_power sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have one_minus_s_sq : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have h_sub_ne_zero : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral.le _
  have h21 : 21 * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    rw [bounded_rational_projection_from_linear_map]
    calc 21 * (zmod_equidistribution_main.sieve_decay_power sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = zmod_equidistribution_main.sieve_decay_power sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 9 * 1 := mul_le_mul_of_nonneg_left hinv h_sub_ne_zero
      _ = zmod_equidistribution_main.sieve_decay_power sc 9 := mul_one _
  linarith

theorem linear_decay_profile_bounded_by_one (r i j : ℕ) (k : ℤ) : linear_decay_profile r i j k ≤ 1 := by
  unfold linear_decay_profile
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem masked_matrix_entry_bounded_by_one (η : ℝ) (m i j : ℕ) (k : ℤ) : masked_matrix_lattice_encoding_matrix_bounds η m i j k ≤ 1 := by
  unfold masked_matrix_lattice_encoding_matrix_bounds
  split_ifs
  · exact linear_decay_profile_bounded_by_one _ _ _ _
  · exact zero_le_one

theorem nonneg_div_five_le_one_fifth {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 / 5 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem nonneg_div_five_le_one {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  have := z.2
  linarith

theorem scaled_masked_matrix_parameter_constraints_at_zero {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (scaled_masked_matrix η m i).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [scaled_masked_matrix, masked_matrix_lattice_encoding_matrix_bounds]
    split_ifs
    · unfold linear_decay_profile
      gcongr
    · exact le_rfl
  · simp only [scaled_masked_matrix]
    exact nonneg_div_five_le_one (masked_matrix_entry_bounded_by_one η m i j k)
  · simp only [scaled_masked_matrix, masked_matrix_lattice_encoding_matrix_bounds]
    split_ifs
    · unfold linear_decay_profile
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by
        rw [le_div_iff₀ hm0]
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      simp [Real.toNNReal_eq_zero.2 (by linarith : (1 : ℝ) - ((i : ℝ) + j) / m ≤ 0)]
    · simp
  · have hb : exp_in_range_condition η k := by
      by_contra hk
      apply kernel_nonzero_2
      simp [scaled_masked_matrix, masked_matrix_lattice_encoding_matrix_bounds, hk]
    obtain ⟨h1, h2⟩ := hb
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hk))
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hk' hη.le)
      linarith
    · have hl : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := (Real.le_log_iff_exp_le (by norm_num)).2 h2
      have linear_le_tower : Real.log (8 / 5) < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hlt : (k : ℝ) + 1 < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have : k + 1 < subexponential_matrix.log_threshold_exponent η := by
        unfold subexponential_matrix.log_threshold_exponent
        exact Int.lt_ceil.2 (by push_cast; exact hlt)
      omega

theorem scaled_masked_matrix_sup_step_function_le_one {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) : (scaled_masked_matrix η m i).iterative_join h η j μ ≤ 1 := by
  unfold grid_function_type.iterative_join
  split_ifs
  · exact nonneg_div_five_le_one (masked_matrix_entry_bounded_by_one η m i j _)
  · exact zero_le_one

theorem scaled_masked_matrix_sup_step_function_le_one_fifth {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) :
    (scaled_masked_matrix η m i).iterative_join h η j μ ≤ 1 / 5 := by
  unfold grid_function_type.iterative_join
  split_ifs
  · exact nonneg_div_five_le_one_fifth (masked_matrix_entry_bounded_by_one η m i j _)
  · exact zero_le

theorem eq_five_smul {η : ℝ} (h : ℝ) (m i : ℕ) :
    (masked_matrix_lattice_encoding_matrix_bounds η m i).iterative_join h η = (5 : ℝ≥0) • (scaled_masked_matrix η m i).iterative_join h η := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold grid_function_type.iterative_join
  split_ifs
  · simp only [scaled_masked_matrix]
    field_simp
  · simp

end spectral_character_approximation.Base.large_sieve_decoupling.monotone_map_inequalities

namespace spectral_character_approximation.Base.large_sieve_decoupling

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter spectral_character_approximation.Base

set_option maxHeartbeats 800000 in
open monotone_map_inequalities in
theorem main_inductive_step_large_sieve_decoupling (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y S Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) (approximation_data_field_sieve_construction.smul 5 (push_product_fst_snd (1 / 5) (fun _ : is_norm_on_R2 κ m => W) y)) (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (5 * δ + sieve_decay_power sc 9) := by
  obtain ⟨mod_Mprime_lift, hC⟩ := spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.monotone_map_inequalities.main_existence_theorem_polytope_transform_property_preservation hH
  refine ⟨mod_Mprime_lift, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC ce hce
  refine ⟨0, c₁ + 10000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ H W _ h_size_component_2 h_all_heights_le y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ _ _ _ extension_defect threshold_bound_indexing_construction
    _ _ h_valuation_iff _
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have l_pos : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hΘ : (100 : ℝ) ≤ Θ := H.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_third_3 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) H.theta_c_le_t
  have h_theta_ge_ten : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h_third_3 (by positivity)
  have s_pow_20_pos : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have h_log_le_7 := log_bound_for_large_S s_pow_20_pos
  have h_log_abs_norm : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow valuation_subring_integral]; ring
  have theta_cubed_bound : Θ ^ 3 ≤ Θ ^ 10 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h_100_le_pow9 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ h_defect_lower_bound (by norm_num))
  have log_sum_height_bound : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right h_100_le_pow9 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.m_le_theta
    have hκ : (κ : ℝ) ≤ Θ := H.kappa_le_theta_2
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hσ : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : Θ * (2 * Θ) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h_siegel_exists : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_sc_lower_bound
    have e : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by push_cast; ring
    rw [e]; linarith
  have hη : 0 < η := H.hη
  have eta_bound : η ≤ 1 / 50 := H.eta_bound
  have h_bounded_dependence_3 : η⁻¹ ≤ sc.T - 1 := by linarith [H.eta_inv_bound]
  have hmn : m ≤ sc.n := H.m_leq_D_n
  have hm1 : 1 ≤ m := H.m_pos
  have a_components_have_property : ∀ α : is_norm_on_R2 κ m, (scaled_masked_matrix η m α.2).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η) := fun α => scaled_masked_matrix_parameter_constraints_at_zero hη hm1 _
  have hp : ∀ (α : is_norm_on_R2 κ m) j μ, (scaled_masked_matrix η m α.2).iterative_join h η j μ ≤ 1 := fun α j μ =>
    scaled_masked_matrix_sup_step_function_le_one h m α.2 j μ
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h_w_nonneg_2 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have h_growth_bound_4 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_w_nonneg_2.le (one_le_pow₀ analytic_approx)) h_size_component_2
  have hq4 : (W : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _)) h_size_component_2
  have log_bound_26 : Real.log N ≤ Θ := H.lattice_norm_exp_bound
  have tail_in_u : Real.log N + 30 * Real.log sc.T ≤ U := by linarith
  have h_lo_bounded : sc.lo ≤ sc.Y := by
    obtain ⟨well_typed_assignment, h_t_2⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    exact ((sc.scaled_component_has well_typed_assignment h_t_2).1).trans (sc.scaled_component_has well_typed_assignment h_t_2).2
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have one_le_ht : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_pow_le_pow_33 : (h * sc.T) ^ c ≤ sc.Y := le_trans H.transcendental_adjoin_dedekind_finite.lower_endpoint_bound h_lo_bounded
  have h_r_bound_le_qy : 1 ≤ sc.Y := le_trans (one_le_pow₀ one_le_ht) h_pow_le_pow_33
  have log_height_nonneg : 0 < sc.Y := by linarith
  have h_extra_bound_2 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_r_bound_le_qy
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have h_det_norm_lower_bound : ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q := by
    intro Q _ hQ
    have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hpos : 0 < sc.Y ^ sc.n * (h * sc.T) ^ c := by positivity
    rw [← Real.log_le_log_iff hpos h_log_height_nonneg_2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hc' : Real.log ((h * sc.T) ^ c) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_pow_le_pow_33
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) h_extra_bound_2]
  have sufficient_condition_up_map_and_cross_product_valuation : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : is_norm_on_R2 κ m),
      (∀ j μ, gg j μ = f ((scaled_masked_matrix η m α.2).iterative_join h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q → Real.log Q ≤ sc.T →
      Nonempty (w.field_sieve_data sc Q gg) := by
    intro f hf rational_in_zmultiples_implies_zero hf1 gg α hg Q _ hQ h_l_bound
    have independent_on_Z : gg = fun j μ => f ((scaled_masked_matrix η m α.2).iterative_join h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst independent_on_Z
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (scaled_masked_matrix η m α.2 j k))
      H.transcendental_adjoin_dedekind_finite hη eta_bound h_bounded_dependence_3 hmn (monotone_map_preserves_property_monotone_matrix_decay_bounds (a_components_have_property α) f hf rational_in_zmultiples_implies_zero hf1)).1 Q (h_det_norm_lower_bound Q hQ) h_l_bound
    rwa [monotone_map_commutes_with_transform _ _ rational_in_zmultiples_implies_zero] at key
  have hex : ∀ (Q : is_norm_on_R2 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) ((scaled_masked_matrix η m α.2).iterative_join h η)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun j μ => min ((scaled_masked_matrix η m α.2).iterative_join h η j μ) (1 / 5))) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun j μ => (scaled_masked_matrix η m α.2).iterative_join h η j μ - 1 / 5)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (scaled_masked_matrix η m α.2).iterative_join h η)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • ((scaled_masked_matrix η m α.2).iterative_join h η +
          fun j μ => min ((scaled_masked_matrix η m α.2).iterative_join h η j μ) (1 / 5)))) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • ((scaled_masked_matrix η m α.2).iterative_join h η +
          fun j μ => (scaled_masked_matrix η m α.2).iterative_join h η j μ - 1 / 5))) := by
    intro Q _ _ h_l_bound α
    have coeff_eq_one := (h_l_bound α).1
    have alpha_snd : Real.log (Q α) ≤ sc.T := by linarith [(h_l_bound α).2]
    refine ⟨sufficient_condition_up_map_and_cross_product_valuation (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => min z (1 / 5)) (fun _ _ z_decomposition => min_le_min_right _ z_decomposition) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => z - 1 / 5) (fun _ _ z_decomposition => tsub_le_tsub_right z_decomposition _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ z_decomposition => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => half_z_le_one (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 5)))
        (fun _ _ z_decomposition => by dsimp only; gcongr) (by simp)
        (fun z hz => half_z_le_one ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 5)))
        (fun _ _ z_decomposition => by dsimp only; gcongr) (by simp)
        (fun z hz => half_z_le_one ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd⟩
  have hcell : ∀ α : is_norm_on_R2 κ m, ∃ ζ : structure_with_cell_distance_bound w sc W
      (fun j μ => (scaled_masked_matrix η m α.2).iterative_join h η j μ - 1 / 5), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro α
    have hε0 : 0 < ε := H.ε_pos
    have h5 : (5 : ℝ) ≤ 16 / ε := by
      rw [le_div_iff₀ hε0]; linarith [H.epsilon_upper_bound_one_over_hundred]
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => scaled_masked_matrix η m α.2 j k - 1 / 5)
      H.transcendental_adjoin_dedekind_finite hη eta_bound h_bounded_dependence_3 hmn (monotone_map_preserves_property_monotone_matrix_decay_bounds (a_components_have_property α) (fun z => z - 1 / 5) (fun _ _ z_decomposition => tsub_le_tsub_right z_decomposition _)
        (zero_tsub _) (fun z hz => tsub_le_self.trans hz))).2 W ?_ ?_
    · rwa [monotone_map_commutes_with_transform _ (fun z => z - 1 / 5) (zero_tsub _)] at key
    · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h5 m) (by positivity)) h_all_heights_le
    · have := Real.log_le_log h_w_nonneg_2 h_growth_bound_4
      linarith
  have cross_product_proportionality := zmod_equidistribution_main.truncation_preserves_distribution_property (p := fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η)
    (θ := (1 / 5 : ℝ≥0)) (q' := fun _ : is_norm_on_R2 κ m => W)
    h_omega_tends_zero hσ hU' hθ h_siegel_exists hp (fun _ => hq4) (fun _ => tail_in_u) y hex hcell h_valuation_iff
  have h_pow_le_bound_6 : lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η)
      (push_product_fst_snd (1 / 5) (fun _ : is_norm_on_R2 κ m => W) y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (δ + sieve_decay_power sc 4) := by
    convert cross_product_proportionality using 2 with α
    funext j μ
    exact (inf_of_le_left (scaled_masked_matrix_sup_step_function_le_one_fifth h m _ _ _)).symm
  have h_entrywise_congruence : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have exists_entropy_bound : ∀ (Q : is_norm_on_R2 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) ((scaled_masked_matrix η m α.2).iterative_join h η)) := by
    intro Q _ _ h_l_bound α
    exact sufficient_condition_up_map_and_cross_product_valuation (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α)
      (h_l_bound α).1 (by linarith [(h_l_bound α).2])
  have graded_eigenvector_fixed := zmod_equidistribution_main.smul_preserves (q := fun _ : is_norm_on_R2 κ m => N) (y := push_product_fst_snd (1 / 5) (fun _ : is_norm_on_R2 κ m => W) y)
    (p := fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 10 * Real.log sc.T) (δ := δ + sieve_decay_power sc 4) h_omega_tends_zero hσ h_entrywise_congruence 5
  have divisibility := graded_eigenvector_fixed exists_entropy_bound
  have h_g_dvd_deriv := divisibility h_pow_le_bound_6
  have h_sum_elim_eq : (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) =
      fun α => (5 : ℝ≥0) • (scaled_masked_matrix η m α.2).iterative_join h η := by
    funext α
    exact eq_five_smul h m α.2
  rw [h_sum_elim_eq]
  refine canonical_submodule_pair.mono_in_U_delta le_rfl ?_ h_g_dvd_deriv
  have hb := weighted_inequality analytic_approx (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
  have h4 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg valuation_subring_integral.le _
  have h1 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg valuation_subring_integral.le _
  have bounded_height_and_index_main_implication : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
  rw [bounded_height_and_index_main_implication]
  linarith

end spectral_character_approximation.Base.large_sieve_decoupling
