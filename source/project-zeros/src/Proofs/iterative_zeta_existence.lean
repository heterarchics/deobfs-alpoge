module

public import Proofs.zeta_approximation_bundle
public import Proofs.zmod_sieve_equidistribution
public import Proofs.smooth_majorant_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

set_option maxHeartbeats 800000 in
theorem iterative_zeta_existence (hH : uniform_nonempty_property) : ∀ c₀ : ℕ, ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → grid_function_type)
      (E : τ → ℕ) (U : ℝ),
    main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m τ M N e P E U →
    (∀ α, Nonempty (w.field_sieve_data sc (2 ^ E α) ((P α).iterative_join h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * (h * sc.T) ^ c₀ ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) + e * Real.log 2 ≤ sc.T / 2) ∧
      (∀ α (Q : ℕ) [NeZero Q], 2 ^ (E α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (E α + 2 * sc.n) * 2 ^ E α →
        Nonempty (w.field_sieve_data sc Q ((P α).iterative_join h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α, Real.log ((2 ^ E α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ 2 ^ (5 * sc.n) ∧
      (∀ α, (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c₀) ≤ 2 ^ E α) ∧
      ∀ α, ∃ ζ' : structure_with_cell_distance_bound w sc (2 ^ (5 * sc.n)) ((P α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ' := by
  intro c₀
  obtain ⟨zeta_assembly_result, hR⟩ := main_assembly_theorem_iterative_zeta_approximation_assembly c₀
  obtain ⟨param_zero, hL⟩ := spectral_character_approximation.canonical_submodule_pair.theorem_sieve_with_fixed_prime_5 hH
  refine ⟨max zeta_assembly_result param_zero, fun ce hce => ?_⟩
  obtain ⟨nat_matrix_to_real, hcR⟩ := hR ce (le_of_max_le_left hce)
  obtain ⟨cS, imag_lower_bound⟩ := hL ce (le_of_max_le_right hce)
  refine ⟨max (max nat_matrix_to_real cS) (2 * c₀ + 3000), ?_⟩
  intro c hc Θ B x w sc h η n m τ _ M N e P E U hN
  have c_rho_lt : nat_matrix_to_real ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_inv_in_s : cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc0 : 2 * c₀ + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have eta_pow_eq_scale : 0 < η := hN.step.coeff_at_shifted_index
  have h_bound_117 : η ≤ 1 / 10000 := hN.step.eta_le_s_neg_three
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hN.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc :=
    (hcR c c_rho_lt Θ B x w sc h η n m τ M N e P E U height_bound_with_discriminant_height_and_lattice_definitions eta_pow_eq_scale (by linarith) hN).1
  have hn := hN.n_eq
  subst hn
  have hc1 : 1 ≤ c := by omega
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hN.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_third_3 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans hN.step.pow_le
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)).trans h_third_3
  have h_scaled_bound_le_threshold : 100 * Θ ≤ sc.T := by nlinarith
  have log_sum_height_bound : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ 1000) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact h_third_3) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have theta_pow_bound_5 : 10000 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_lo_bounded : sc.lo ≤ sc.Y := by
    obtain ⟨p0, hp0⟩ : sc.ω.S.Nonempty := by
      by_contra kernel_nonzero_2
      rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero_2
      have h1 := sc.ω.gaussian_sum_one_dim_bound
      rw [kernel_nonzero_2, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.scaled_component_has p0 hp0).1.trans (sc.scaled_component_has p0 hp0).2
  have one_le_ht : sc.T ≤ h * sc.T := by nlinarith
  have h_pow_le_pow_33 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
  have hTY : sc.T ≤ sc.Y := one_le_ht.trans (h_pow_le_pow_33.trans (hN.transcendental_adjoin_dedekind_finite.lower_endpoint_bound.trans h_lo_bounded))
  have log_height_nonneg : 0 < sc.Y := by linarith
  have sc_t_le_h : 0 < h * sc.T := by linarith
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two_2 := Real.log_two_lt_d9
  have log_nonneg_14 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have log_le_log_2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral one_le_ht
  have l_le_l_plus_kq := hN.step.hT
  have subfield_gen_canonical_le : 2 * Real.log 2 ≤ Real.log sc.Y := by
    have bounded_rational_projection_from_linear_map : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← bounded_rational_projection_from_linear_map]
    exact Real.log_le_log (by norm_num) (by linarith)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_sep := hN.step.param_b_n_k_product
  have log_bound_2 : (sc.n : ℝ) * (2 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left subfield_gen_canonical_le quadratic_form_real_part_nonnegativity
  have h_not_in_range : (sc.n : ℝ) ≤ 2 * (sc.n * Real.log 2) := by nlinarith
  have h_log_bound_101 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := hN.log_bound_9
  have h_c0_ne_zero : ((2 * c₀ + 3000 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc0
  push_cast at h_c0_ne_zero
  have h_log_ineq_5 : (2 * c₀ + 3000 : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_right h_c0_ne_zero (log_nonneg_14.trans log_le_log_2)
  have h_cs_le_c : (cS : ℝ) ≤ c := by exact_mod_cast h_inv_in_s
  have log_ineq_3 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    (mul_le_mul_of_nonneg_right h_cs_le_c log_nonneg_14).trans (mul_le_mul_of_nonneg_left log_le_log_2 (by positivity))
  have log_bound_42 : (c₀ : ℝ) * Real.log sc.T ≤ c₀ * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_left log_le_log_2 (by positivity)
  have nonvanishing_log_representation : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  have h_degree_le_base : ∀ α, 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ E α * Real.log 2 := by
    intro α
    have h1 := Real.log_le_log (by positivity) (hN.zeta_bound_3 α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_e_bounded : ∀ α, (E α : ℝ) * Real.log 2 ≤ Θ := by
    intro α
    have h1 : (E α : ℝ) ≤ e := by exact_mod_cast hN.E_le_of_singletons_le α
    nlinarith [hN.h_log_bound_150]
  have hU := hN.U_at_least_100
  have exp_nilpotent_intertiner : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right h_bound_117 h3.le]
  have h_log_bound_68 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_nonneg_3 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have from_membership : ((log_threshold_exponent η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [log_threshold_exponent]; exact Int.ceil_lt_add_one _
  have h_one_le_k : Real.log 1.8 / η ≤ ((log_threshold_exponent η : ℤ) : ℝ) := by rw [log_threshold_exponent]; exact Int.le_ceil _
  have h_eta_identity : ((log_threshold_exponent η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right from_membership eta_pow_eq_scale
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_k_pos : (0 : ℝ) < ((log_threshold_exponent η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_log_bound_68 eta_pow_eq_scale) h_one_le_k
  have h_witness_10 : (0 : ℤ) ≤ log_threshold_exponent η := by
    have : (0 : ℤ) < log_threshold_exponent η := by exact_mod_cast h_k_pos
    omega
  have h_exp_bound_26 : Real.exp (((log_threshold_exponent η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((log_threshold_exponent η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h_eta_identity
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_k_le_card : ((log_threshold_exponent η : ℤ) : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr eta_pow_eq_scale.le) (by linarith)
    linarith [hN.step.eta]
  have hm : m ≤ sc.n := by exact_mod_cast hN.m_leq_D_n
  have hsup := imag_lower_bound c h_inv_in_s B x w sc h η m 0 (log_threshold_exponent η)
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hN.transcendental_adjoin_dedekind_finite h_omega_tends_zero eta_pow_eq_scale (by linarith) h_witness_10
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hN.transcendental_adjoin_dedekind_finite.h_inv_le_tau)
    (h_exp_bound_26.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm le_rfl le_rfl
  have hlo : ∀ α, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ E α * Real.log 2 := by
    intro α
    have h1 := h_degree_le_base α
    have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hN.step.h_threshold_8
    have h2 : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 3 * sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_norm_bound_22 : Real.log 5 ≤ 3 * Real.log 2 := by
    have opaque_ten_hypothesis_implication_chain : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← opaque_ten_hypothesis_implication_chain]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have log_five_nonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hm' : (m : ℝ) ≤ sc.n := hN.m_leq_D_n
  have h_log_bound_99 : (m : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) :=
    mul_le_mul hm' h_norm_bound_22 log_five_nonneg quadratic_form_real_part_nonnegativity
  have log_nonneg_25 : 0 ≤ Real.log (h * sc.T) := log_nonneg_14.trans log_le_log_2
  have h_nonneg_52 : 0 ≤ (c₀ : ℝ) * Real.log (h * sc.T) := mul_nonneg (by positivity) log_nonneg_25
  have h_log_nonneg_11 : 0 ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg quadratic_form_real_part_nonnegativity (by linarith)
  have h_log_bound_115 : 2 * ((sc.n : ℝ) * Real.log 2) ≤ Θ := by linarith
  have h_log5_bound : (sc.n : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) := mul_le_mul_of_nonneg_left h_norm_bound_22 quadratic_form_real_part_nonnegativity
  have h2n : (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos sc_t_le_h _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_t_pow_bound_5 : sc.T ^ 10 ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos valuation_subring_integral _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have coordinate_satisfies_H : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) := by
    rw [nonvanishing_log_representation, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h_log_bound_99, log_ineq_3, h_log_bound_101, h_not_in_range]
  have hz2 : Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) ≤ sc.T / 4 := by
    rw [nonvanishing_log_representation, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h_log_bound_115, h_scaled_bound_le_threshold, h_theta_ge_100]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_, fun α Q _ h_q_plus_one_bound card_lower_bound_5 => ?_, fun α => ⟨?_, ?_, ?_, ?_⟩,
    fun α => ?_, ?_, fun α => ?_, fun α => ?_⟩
  ·
    refine (hsup (P α) (hN.encoding_cond α)).1 (2 ^ E α) ?_ ?_
    · rw [nonvanishing_log_representation]; exact hlo α
    · rw [nonvanishing_log_representation]; linarith [h_e_bounded α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h2n (by positivity)
  · rw [nonvanishing_log_representation]
    push_cast
    linarith [h_e_bounded α, hN.h_log_bound_150]
  · have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h_log_ratio : Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast h_q_plus_one_bound)
    have hhi : Real.log Q ≤ Real.log  ((2 ^ (E α + 2 * sc.n + E α) : ℕ) : ℝ) :=
      Real.log_le_log q_pos_3 (by rw [pow_add]; exact_mod_cast card_lower_bound_5)
    rw [nonvanishing_log_representation] at h_log_ratio hhi
    push_cast at h_log_ratio hhi
    refine (hsup (P α) (hN.encoding_cond α)).1 Q ?_ ?_
    · linarith [hlo α]
    · linarith [h_e_bounded α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h_t_pow_bound_5 (by positivity)
  · rw [nonvanishing_log_representation]; push_cast; linarith [h_degree_le_base α]
  · rw [nonvanishing_log_representation]; push_cast; linarith [h_e_bounded α]
  · rw [nonvanishing_log_representation]; push_cast; linarith [h_e_bounded α]
  · rw [nonvanishing_log_representation]; linarith [h_e_bounded α]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h_log5_bound, log_bound_42, h_log_ineq_5, h_log_bound_101, h_not_in_range, h_nonneg_52, log_nonneg_25]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h_degree_le_base α, log_bound_2, h_log_ineq_5, h_nonneg_52, log_nonneg_25, h_log_nonneg_11]
  · exact (hsup (P α) (hN.encoding_cond α)).2 (2 ^ (5 * sc.n)) coordinate_satisfies_H hz2

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
