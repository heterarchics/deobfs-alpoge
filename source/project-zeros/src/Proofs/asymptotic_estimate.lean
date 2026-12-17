module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.locality_smoothed_measure
import Proofs.centroid_distance_iterate_norm
import Proofs.multivariate_growth_bound
import Proofs.upper_bound_rat_estimate
import Proofs.embedding_height_approximation
import Proofs.predicate_height_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure spectral_character_approximation.cone_evaluation_bounds

open Classical

namespace linear_and_polynomial_decay_bounds

theorem sqrt_power_bound {mk_renaming_perm is_valuation_weight_element option_elim_extend ϖ sign_order_encard_bounds t : ℝ} (h_aeval_eq_submodule : mk_renaming_perm ≤ 4) (r_expression : 0 ≤ is_valuation_weight_element) (h_map_injective : 0 ≤ option_elim_extend) (hϖ : 1 ≤ ϖ) (ht : t ≤ 1)
    (hc : ϖ * (4 * is_valuation_weight_element + 4 * option_elim_extend + 2) + 4 ≤ sign_order_encard_bounds) : mk_renaming_perm * is_valuation_weight_element + t ≤ sign_order_encard_bounds / ϖ := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : mk_renaming_perm * is_valuation_weight_element ≤ 4 * is_valuation_weight_element := mul_le_mul_of_nonneg_right h_aeval_eq_submodule r_expression
  have h2 : mk_renaming_perm * is_valuation_weight_element + t ≤ 4 * is_valuation_weight_element + 4 * option_elim_extend + 2 := by linarith
  have h3 : (mk_renaming_perm * is_valuation_weight_element + t) * ϖ ≤ (4 * is_valuation_weight_element + 4 * option_elim_extend + 2) * ϖ := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

theorem bound_N_times_T_inv {mk_renaming_perm o r T : ℝ} (h_aeval_eq_submodule : mk_renaming_perm ≤ 4) (ho : 0 ≤ o) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (two_r_t_eq_rho : 17 * (r + 1) ^ 2 ≤ T ^ (1 / 10 : ℝ)) :
    mk_renaming_perm * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) + T⁻¹ ≤ 1000 * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.2 valuation_subring_integral
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have hX : 0 ≤ (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := by positivity
  have h1 : mk_renaming_perm * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) ≤
      4 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) := mul_le_mul_of_nonneg_right h_aeval_eq_submodule hX
  have h2 : 4 * (r + 1) ^ 2 * o ≤ 1000 * r ^ 2 * o :=
    mul_le_mul_of_nonneg_right (by nlinarith) ho
  have h3 : (4 * (r + 1) ^ 2 + 4 * (2 * r + r + 3) + 1) * T⁻¹ ≤ 17 * (r + 1) ^ 2 * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha.le
  have h4 : 17 * (r + 1) ^ 2 * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_right two_r_t_eq_rho ha.le
  rw [e]
  nlinarith [h1, h2, h3, h4]

end linear_and_polynomial_decay_bounds

theorem main_complexity_bound_main_existence_and_moment_bounds : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o →
    o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ, ∀ v : option_int_type,
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y)))
        (sign_order_encard_bounds / (2 / 5 * h)) (C₀ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨1000, by norm_num, fun C hC ce => ⟨10000 * (⌈1000 * (C / 1000)⌉₊ + 1), fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction hr1 hrm hmn h_intro_ctx hq hlq h_remaining_23 h_extra_15
    hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image hδ hU S v
  have range_bdd_above : 1 ≤ C / 1000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have thousand_le_max : 1000 * (C / 1000) = C := by ring
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [matrix_reduction.ge]
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_scaled_bound_le_threshold : Θ ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.T :=
    (pow_le_pow_right₀ h_defect_lower_bound hc).trans matrix_reduction.pow_le
  have height_product_bound : sc.T ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ h :=
    (pow_le_pow_right₀ analytic_approx hc).trans graded_ring_inst.t_pow_le_h
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) graded_ring_inst.t_pow_le_h
  have one_le_ht : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have hΛ : (h * sc.T) ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.ω.Λ :=
    (pow_le_pow_right₀ one_le_ht hc).trans graded_ring_inst.scale_bound
  have h_convolution : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have h_q_exists_3 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have complexification_tensor_lift : 1 ≤ Real.log q := by
    have not_in_t1 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.sc_T_lower_bound]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.sc_T_lower_bound]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have h_nonneg_12 : 0 ≤ y_common_value S.st.y := by
    unfold y_common_value; split_ifs
    exacts [dist_nonneg, le_rfl]
  have h_one_le_nu := rat_bound_upper_estimates.upper_bound_rat_bound_upper_estimates (by linarith) h_o_nonneg S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := multivariate_growth_bound.round_gamma_bounds (C / 1000) sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o sign_order_encard_bounds
    (y_common_value S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) range_bdd_above sc.sc_T_lower_bound matrix_reduction.ge h_scaled_bound_le_threshold height_product_bound hΛ matrix_reduction.hT
    (by exact_mod_cast hr1) hrM matrix_reduction.names complexification_tensor_lift hlq (by rw [thousand_le_max]; exact h_remaining_23) (by rw [thousand_le_max]; exact h_extra_15)
    hD0 hD1 hR1 h_o_nonneg h_eq_image h_nonneg_12 h_one_le_nu (by positivity) hch
  dsimp only at N
  obtain ⟨⟨height_bound_with_discriminant_height_and_lattice_definitions, h_height_bound_6, h_t_sq_ge_9, hTS, cast_expansion_eq, hδ1, hδ2, hwit⟩, ⟨h_partial_choice, h_witness_54⟩, ⟨exp_rho_eq, hσ1, threshold_x, h_mem_filter_2, heR, h_le_degree⟩,
      ⟨deficiency_eq_one, valuation_compat_2, term_lfbkim, elliptic_curve_identities, hc1, -, -⟩, -, -, ⟨-, h_mem_filter_3, -, -⟩⟩ := N
  have sieve_card_bound : parameter_constraints_predicate_height_bounds ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨h_height_bound_6, h_t_sq_ge_9, hTS, cast_expansion_eq, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := combinatorial_identities_and_iterate_bounds.iterate_boxed_property sieve_card_bound hr1 (y := S.st.y) (by linarith) hD0 h_o_nonneg h_partial_choice h_witness_54 S.st.rat
  have h_apply_3 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact h_mem_filter_2
  have h_p_divides := spectral_character_approximation.sieve_equidistribution.transformed_Y_entropy_bound (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q')
    sieve_card_bound v 0 (by rw [NNReal.coe_zero, add_zero]; exact exp_rho_eq) hσ1 threshold_x h_apply_3
    (by rw [NNReal.coe_zero, add_zero]; exact heR) h_le_degree hrows
  simp only [NNReal.coe_zero, add_zero] at h_p_divides
  have h_aeval_eq_submodule : ((spectral_character_approximation.Filter.mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> simp [spectral_character_approximation.Filter.mk_renaming_perm] <;> norm_num
  have aeval_homogeneous_scaling_span_integrality_transcendence := predicate_smul_bound sieve_card_bound (spectral_character_approximation.Filter.mk_renaming_perm v) (by linarith) heR h_le_degree h_p_divides
  have t_pow_seventeen_bound : (17 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
    have h_c_ge_1000 : 1000 ≤ c := by
      have : 10000 ≤ 10000 * (⌈1000 * (C / 1000)⌉₊ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    calc (17 : ℝ) ^ (1000 : ℕ) ≤ 100 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ Θ ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) matrix_reduction.ge _
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound h_c_ge_1000
      _ ≤ sc.T := matrix_reduction.pow_le
  have apply_bound_lemma : (17 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc (17 : ℝ) = ((17 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) t_pow_seventeen_bound (by norm_num)
  have omega1_relation : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr' : (r : ℝ) + 1 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hrM.trans ((le_mul_of_one_le_right omega1_relation complexification_tensor_lift).trans h_mem_filter_3)
  have hp : sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 10 : ℝ) := by
    have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le one_pos analytic_approx
    rw [← Real.rpow_add valuation_subring_integral, ← Real.rpow_add valuation_subring_integral]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have two_r_t_eq_rho : 17 * ((r : ℝ) + 1) ^ 2 ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    calc 17 * ((r : ℝ) + 1) ^ 2 = 17 * (((r : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) := by gcongr
      _ ≤ _ := hp
  refine predicate_implies_scaled_inequality_component_bounds (predicate_monotone_upper_predicate_height_bounds aeval_homogeneous_scaling_span_integrality_transcendence ?_ le_rfl ?_)
  · exact linear_and_polynomial_decay_bounds.sqrt_power_bound h_aeval_eq_submodule valuation_compat_2 term_lfbkim deficiency_eq_one hδ2 hc1
  · exact linear_and_polynomial_decay_bounds.bound_N_times_T_inv h_aeval_eq_submodule h_o_nonneg (by exact_mod_cast hr1) analytic_approx two_r_t_eq_rho

end spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates
