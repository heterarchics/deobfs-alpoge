module
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.box_metric_shift_bound
public import Proofs.product_metric_properties
public import Proofs.asymptotic_dominance
public import Proofs.sieve_equidist_bound
public import Proofs.free_lattice_independence


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_parametric_existence_and_error_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.cone_evaluation_bounds

open Classical

set_option maxHeartbeats 800000 in
theorem main_lemma_large (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    zmod_equidistribution_main.sieve_condition sc →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.field_sieve_data sc Q₁ ((grid_function_type.exists_J_prime_halved (g a)).iterative_join h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : option_int_type, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (zmod_shift_add (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))) (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y)))
        ((C * r * δ + C * r ^ 2 * o) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 3 + Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 10) := by
  refine ⟨0, fun ce _ => ⟨12, fun C hC A => ?_⟩⟩
  obtain ⟨c₁, hc₁⟩ := asymptotic_dominance_bound.asymptotic_dominance A
  refine ⟨max c₁ 1000, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction hr1 hrm hmn h_intro_ctx h_cc_nonzero eta_le_one h_eq_q h_log_inverse_eq hq'
    h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction hT S Q₀ Q₁ _ _ prod_monic hQ₁ h_bound_49 hlo h_hi_bound h_log_eq J R' choose_r_prime
    h_r_prime_ge_two v boolean_component_weight
  have hΘ : 100 ≤ Θ := matrix_reduction.ge
  have h_third_3 : Θ ^ c ≤ sc.T := matrix_reduction.pow_le
  have h_card_bound_59 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := matrix_reduction.names
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have h_c_ge_1000 : (1000 : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_right c₁ 1000) hc
  have h_scaled_bound_le_threshold : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at h_c_ge_1000
      norm_num at h_c_ge_1000
    have h1 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
      calc Θ = (Θ ^ c) ^ ((c : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ sc.T ^ ((c : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg (by linarith) _) h_third_3 (by positivity)
    refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le analytic_approx ?_)
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_c_ge_1000
  have root_le_t : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral _
  have h_t_pow_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hcard : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have pos_diff_sum : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_left (r + 1) pos_diff_sum
  have h_fixes_mem : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
  have h_le_submodule : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_card_bound_59 h_scaled_bound_le_threshold
  have h_card_le_prod : (Fintype.card σ₀ : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast h_fixes_mem
  have h_r_plus_one_le_card : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast hrM
  have threshold_x : (Fintype.card σ₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_card_le_prod h_le_submodule
  have h_log_bound_62 : Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hq_filter_right : 0 ≤ Real.log Q₁ := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q₁)
  have omega1_relation : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have h1 := S.abv (fun _ => Q₁) (fun _ => hQ₁) (fun _ => ⟨hlo, h_hi_bound⟩) J
  have h2 := box_metric_scaling.scalar_mul_component_bound r h_delta_nonneg_3 h1
  have hS' : (Fintype.card σ₀ : ℝ) * Real.log Q₁ ≤ Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h_card_le_prod hq_filter_right) (mul_le_mul_of_nonneg_left h_log_bound_62 omega1_relation)
  have infimum_related_value := product_metric_properties.product_property_with_cardinality_bound hT r threshold_x h_log_bound_62 J hS'
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases boolean_component_weight with h' | h' | h'
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
  have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [mk_renaming_perm]
    | some u =>
      show ((mk_renaming_perm (some u) : ℝ≥0) : ℝ) ≤ 4
      simp only [mk_renaming_perm]
      norm_num
  have hρ : (r : ℝ) + ((0 : ℝ≥0) : ℝ) ≤ sc.T := by
    rw [NNReal.coe_zero, add_zero]
    linarith
  have h_log_prod_bound : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    exact mul_le_mul_of_nonneg_left h_log_bound_62 omega1_relation
  have cumulative_implication : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have q_ne_zero_6 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hQ' : ∀ _α : σ₀ × Fin (r + 1), (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := fun _ =>
    le_trans (mul_le_mul_of_nonneg_left cumulative_implication q_ne_zero_6) prod_monic
  have hq3 : ∀ _α _β : σ₀ × Fin (r + 1), 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    intro _ _
    have hk : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * q' := by positivity
    have := mul_le_mul_of_nonneg_left cumulative_implication hk
    calc 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ 3 ^ r * ((r : ℝ) + 1) * q' * sc.T ^ 10 := this
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_eq_q
  have nonvanishing_log_representation : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₀ : ℝ)) + Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Finset.prod_const, Finset.card_univ, Real.log_pow,
      ← mul_add]
    have padic_val_bound : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * (Real.log Q₀ + Real.log Q₁) ≤
        sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
      have hx : Real.log Q₀ + Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hx omega1_relation) (mul_le_mul_of_nonneg_right h_le_submodule root_le_t)
    refine le_trans padic_val_bound ?_
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h3 := sieve_equidistribution.approximation_error_bound_sieve_equidistribution (Φ := σ₀) (r := r) (Q := fun _ => Q₁) (q := fun _ => q) (Q' := fun _ => Q₀)
    (q' := fun _ => q') hT v hv' 0 hρ _ _ h2 infimum_related_value h_log_prod_bound hQ' hq3 nonvanishing_log_representation h_le_submodule
  have h4 := smul_le_mono h3 (mk_renaming_perm v)
  refine le_monotone_in_delta h4 ?_
  have hX : 0 ≤ (r : ℝ) * δ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) h_delta_nonneg_3) (Real.sqrt_nonneg _)
  have he1 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := Real.rpow_nonneg valuation_subring_integral _
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral _
  have hκ : 0 ≤ sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) :=
    Real.sqrt_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_e_eq_zero : 0 ≤ ((r : ℝ) + 1) * r * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card σ₀)) +
      8 * ((r : ℝ) + 1) * r * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) +
      zmod_equidistribution_main.sieve_decay_power sc 5 := by
    have ha : 0 ≤ ((r : ℝ) + 1) * r := mul_nonneg (by linarith) hr0
    exact add_nonneg (add_nonneg (mul_nonneg ha (mul_nonneg he1 (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hr0) hκ)) h_e_sq_le_iterate
  have aeval_homogeneous_scaling_span_integrality_transcendence := hc₁ c (le_trans (le_max_left c₁ 1000) hc) Θ sc (Fintype.card (σ₀ × Fin (r + 1))) r
    (Fintype.card σ₀) hT hΘ h_third_3 h_card_bound_59 hrM h_fixes_mem
  have h_mul_le_mul_15 := mul_le_mul_of_nonneg_right h_aeval_eq_submodule (add_nonneg hX h_e_eq_zero)
  have hCX := mul_nonneg (sub_nonneg.mpr hC) hX
  have hY : 0 ≤ C * r ^ 2 * o * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hr0 2)) h_o_nonneg) (Real.sqrt_nonneg _)
  linarith [h_mul_le_mul_15, hCX, hY, aeval_homogeneous_scaling_span_integrality_transcendence]

end spectral_character_approximation.sieve_construction_estimates.main_parametric_existence_and_error_bounds
