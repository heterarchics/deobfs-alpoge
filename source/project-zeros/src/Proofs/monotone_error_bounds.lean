module
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.sieve_multilinear_bound
public import Proofs.approximation_transfer_2
public import Proofs.sieve_polynomial_bounds


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_parametric_existence_and_error_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.cone_evaluation_bounds

open Classical

private theorem monotone_approximation_error_bound {w : main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {R R' o o' e : ℝ}
    (h : approximable_by_ball y R o) (hn : corner_distance_structure y' y e) (he : e ≤ 0) (hR : R ≤ R') (ho : o ≤ o') : approximable_by_ball y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hu
    refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt hR ha)⟩
    rw [← h1]
    exact u.anti (by linarith)
  · have h3 := hn X hX
    linarith [dist_triangle u (y.Y X) (y'.Y X), dist_comm (y.Y X) (y'.Y X)]

private theorem power_inequality_exponent_scale_reduction_transfer {y T : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y) (hT : y ^ k ≤ T) :
    y ≤ T ^ ((1 : ℝ) / k) := by
  calc y = (y ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hk).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hy k) hT (by positivity)
    _ = T ^ ((1 : ℝ) / k) := by rw [one_div]

theorem main_lower_bound_existence_main_parametric_existence_and_error_bounds (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ,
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
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))))
        (((Fintype.card σ₀ * R' : ℕ) : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨2000 + 243 * (⌈|A|⌉₊ + 2), fun c hc => ?_⟩⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ hs hst hr1 hrm hmn not_indep_x h_cc_nonzero eta_le_one h_eq_q h_log_inverse_eq hq'
    h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction eval2_homogeneous_scaling_compatible_embedding_lifting S Q₀ Q₁ _ _ h_log_height_nonneg_2 h_q_plus_one_bound h_order_preserving h_log_y_eq h_log_height_eq_3 nonvanishing_log_representation J R'
    choose_r_prime h_r_prime_ge_two v boolean_component_weight
  haveI := kernel_nonzero_2
  have hc1 : 2000 ≤ c := le_trans (Nat.le_add_right 2000 _) hc
  have norm_inv_two_complex_le_one : (⌈|A|⌉₊ + 2) * 243 ≤ c := by
    rw [mul_comm]
    exact le_trans (Nat.le_add_left _ _) hc
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) hc1)
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hst.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have eigenvector_witness : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_defect_lower_bound hk).trans hst.pow_le
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T := by
      rw [← pow_mul, show 2 * 1000 = 2000 by norm_num]
      exact eigenvector_witness 2000 hc1
    have h2 := power_inequality_exponent_scale_reduction_transfer (k := 1000) (by norm_num) (pow_nonneg h_cast_nonneg_4 2) h1
    rwa [show ((1000 : ℕ) : ℝ) = 1000 by norm_num] at h2
  have theta_plus_four_le : Θ + 4 ≤ Θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_theta_ge_100 h_cast_nonneg_4
    rw [sq]
    linarith
  have hσ1 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos
  have hMr : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h2 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    exact le_mul_of_one_le_left h2 h1
  have h_card_bound_59 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hst.names
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> norm_num [mk_renaming_perm]
  have hρ : ((mk_renaming_perm v : ℝ≥0) : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    push_cast
    linarith
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    rintro u rfl
    rcases boolean_component_weight with h | h | h
    · cases h
      norm_num
    · cases h
      norm_num
    · cases h
  have hY : (1 : ℝ) ≤ sc.Y := by
    have := (additive_combinatorics_sieve.field_bound_chains.lo_le_Y_and_seven_le_Y sc).2
    linarith
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := by
    have h1 : sc.T ^ c ≤ h := hs.t_pow_le_h
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
    linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have h_mem_t : h ≤ (h * sc.T) ^ c := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le analytic_approx
    have h2 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
    exact h1.trans (le_self_pow₀ h2 hc0)
  have h_degree_bound_3 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ := by
    have hτ : sc.T * h⁻¹ ≤ sc.τ := hs.h_bound_le_tau
    have t_plus_s1_ne : (10 : ℝ) ≤ sc.T ^ 10 := by
      have := le_self_pow₀ analytic_approx (by norm_num : (10 : ℕ) ≠ 0)
      linarith
    have h_strict_witness : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hY (Nat.le_mul_of_pos_left _ (by norm_num))
    have h_pow_le_pow_three : (0 : ℝ) ≤ sc.Y ^ (3 * sc.n) := pow_nonneg log_height_nonneg _
    have h_scaled_le : sc.Y ^ (3 * sc.n) * h ≤ q' := le_trans (mul_le_mul_of_nonneg_left h_mem_t h_pow_le_pow_three) hq'
    have log_height_bound_3 : sc.Y ^ (3 * sc.n) * h * sc.T ^ 10 ≤ Q₀ :=
      le_trans (mul_le_mul_of_nonneg_right h_scaled_le (pow_nonneg valuation_subring_integral.le 10)) h_log_height_nonneg_2
    have h1 : 10 * sc.Y ^ sc.n ≤ sc.T ^ 10 * sc.Y ^ (3 * sc.n) :=
      mul_le_mul t_plus_s1_ne h_strict_witness (pow_nonneg log_height_nonneg _) (pow_nonneg valuation_subring_integral.le 10)
    have g_nonzero_tau : 0 ≤ sc.T * h⁻¹ := mul_nonneg valuation_subring_integral.le (inv_nonneg.mpr height_bound_with_discriminant_height_and_lattice_definitions.le)
    calc 10 * sc.Y ^ sc.n * sc.T ≤ (sc.T ^ 10 * sc.Y ^ (3 * sc.n)) * sc.T := mul_le_mul_of_nonneg_right h1 valuation_subring_integral.le
      _ = sc.T * (sc.Y ^ (3 * sc.n) * sc.T ^ 10) := by ring
      _ = (sc.T * h⁻¹) * (sc.Y ^ (3 * sc.n) * h * sc.T ^ 10) := by
        field_simp
      _ ≤ sc.τ * Q₀ := mul_le_mul hτ log_height_bound_3 (by positivity) (by linarith [sc.tau_positive_2])
  have hE := sieve_equidistribution.secondary_sieve_bound (Q := fun _ : σ₀ × Fin (r + 1) => Q₁)
    (Q' := fun _ : σ₀ × Fin (r + 1) => Q₀) eval2_homogeneous_scaling_compatible_embedding_lifting v hv' 0 (mk_renaming_perm v) hρ (fun α => J α.1) (fun _ => h_degree_bound_3)
    (fun _ => nonvanishing_log_representation) hnm
  have hN := (sieve_equidistribution.transform_preserves_approximation (q' := fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
    (sieve_support_bounds.sieve_multilinear_bound w r J)).smul (mk_renaming_perm v)
  refine monotone_approximation_error_bound hE hN (by simp) ?_ ?_
  ·
    have h_pos_fraction : 0 < 2 / 5 * h := by linarith
    rw [Real.coe_toNNReal _ h_pos_fraction.le, le_div_iff₀ h_pos_fraction]
    push_cast
    have hσ : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h_r_ne_zero : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
    have h1 := le_mul_of_one_le_left h_r_ne_zero hσ
    have h2 : sc.G ^ 2 * (2 / 5 * h) = 2 / 5 * h * sc.G ^ 2 := mul_comm _ _
    linarith
  ·
    have h_theta_power_bound_2 : (Θ ^ (⌈|A|⌉₊ + 2)) ^ 243 ≤ sc.T := by
      rw [← pow_mul]
      exact eigenvector_witness _ norm_inv_two_complex_le_one
    have theta_pow_le_u := power_inequality_exponent_scale_reduction_transfer (k := 243) (by norm_num) (pow_nonneg h_cast_nonneg_4 _) h_theta_power_bound_2
    have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 5 = (sc.T ^ ((1 : ℝ) / ((243 : ℕ) : ℝ)))⁻¹ := by
      unfold zmod_equidistribution_main.sieve_decay_power
      rw [Real.rpow_neg valuation_subring_integral.le]
      norm_num
    have theta_pow_pos : 0 < Θ ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hA : Θ ^ A * 200 ≤ Θ ^ (⌈|A|⌉₊ + 2) := by
      have h1 : Θ ^ A ≤ Θ ^ (⌈|A|⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound ((le_abs_self A).trans (Nat.le_ceil _))
      have h2 : (200 : ℝ) ≤ Θ ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right h_theta_ge_100 h_cast_nonneg_4
        rw [sq]
        linarith
      rw [pow_add]
      exact mul_le_mul h1 h2 (by norm_num) (pow_nonneg h_cast_nonneg_4 _)
    have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have transition_matrix_existence : 0 < Θ ^ (⌈|A|⌉₊ + 2) := pow_pos (by linarith) _
    rw [h_sum_bound_3, Real.rpow_neg h_cast_nonneg_4]
    have hfin : (Θ ^ A * 200)⁻¹ ≤ (Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200 := by
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr theta_pow_pos.le) hM1) (by norm_num)
    exact ((inv_anti₀ transition_matrix_existence theta_pow_le_u).trans (inv_anti₀ (mul_pos theta_pow_pos (by norm_num)) hA)).trans hfin

end spectral_character_approximation.sieve_construction_estimates.main_parametric_existence_and_error_bounds
