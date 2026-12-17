module

public import Proofs.spectral_gap_equidistribution
public import Proofs.lwe_rounding_error_bound
public import Proofs.diophantine_approximation_bound_3
public import Proofs.free_lattice_independence
public import Proofs.valuation_ordering_property
public import Proofs.tower_map_additivity
public import Proofs.approximation_transfer_2
public import Proofs.predicate_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem main_existence_theorem_main_sieve_estimate_3 : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {K P' P : σ → grid_function_type} {q q₂ q₃ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val height_cardinality_instances s : ℝ} (θ : ℝ≥0) (u : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, (P' α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ height_cardinality_instances → height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α) ≤ height_cardinality_instances ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 40 * Real.log sc.T ≤ U) →
    zc ≤ lo → lo + ((c : ℝ) + 60) * Real.log sc.T ≤ U →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, q₃ α ∣ q₂ α) → (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₂ α) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 20 * Real.log sc.T) →
    shift_invariance_bounds u R D o → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η K) u lo U δ →
    (∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → norm_from_origin ((scale_tower θ u).Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (q₂ α) (approx_bound_fn h η P' α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (δ' * Real.sqrt (Fintype.card σ))) →
    valuation_ordering_property u S Λ e₀ →
    parameter_constraints_predicate_height_bounds diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * (θ + 1) * s * (1 + Real.log (s / radius_val)) + 3 ≤ S₁ → D + S₁ ^ 6 * Real.log diophantine_approximation_data_diophantine_homogeneous_fraction ≤ diophantine_approximation_data_diophantine_homogeneous_fraction / 10 ^ 9 →
    ∃ st : approximation_data_admissible_function_sieve w sc h η P q'' (D + 3 * S₁ ^ 6 * Real.log diophantine_approximation_data_diophantine_homogeneous_fraction) (R + 20 * (θ + 1) * s * (1 + Real.log (s / radius_val)) + 3)
        (o + (2 * θ + 8) * radius_val)
        (Real.sqrt (spectral_gap_threshold sc (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α)) (Fintype.card σ) height_cardinality_instances
          (δ + 3 * zmod_equidistribution_main.sieve_decay_power sc 4) (δ' + 4 * zmod_equidistribution_main.sieve_decay_power sc 4) e₀ Λ S / Fintype.card σ)),
      st.y = injective_reindex 1 q'' (scale_tower θ u) ∧
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * zmod_equidistribution_main.sieve_decay_power sc 4) := by
  obtain ⟨tuple_x, hcb⟩ := main_equidistribution_existence
  obtain ⟨cc, hcc⟩ := zmod_equidistribution_main.existence_of_constant_c
  obtain ⟨mv_poly_add_coeff, hca⟩ := zmod_equidistribution_main.truncation_step2_exists_c
  refine ⟨max (max tuple_x cc) mv_poly_add_coeff, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ K P' P q q₂ q₃ q'' Q _ _ _ _ _ R D o δ δ' S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val height_cardinality_instances s θ u
    hT he hsup h_holds_free_eval map_nonzero result_x hθ hKP h_witness_39 hσ sc_reaches_one_le h_sc_reaches gram_det_result hU hq linarith_step eighth_arg h_arg q2_le_q decay_bound_2 obtain_remainder h_deriv_arg h_final_condition
    h_mem_3 hQ log_height_rational_bound h_valuation_iff h_red hle infimum_related_value sieve_card_bound hs1 hsS h_log_inverse_eq hRS h_last_hyp_2
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have t_pow_le_truncation : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ analytic_approx
  have h_span_exists : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun hab => pow_le_pow_right₀ analytic_approx hab
  have hcast : ∀ {x y : ℝ} (n : ℕ), 0 ≤ x → x * sc.T ^ n ≤ y → x ≤ y :=
    fun n hx hxy => le_trans (le_mul_of_one_le_right hx (t_pow_le_truncation n)) hxy
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h_q3_le_q2 : ∀ α, (q₃ α : ℝ) ≤ q₂ α := fun α => hcast _ (Nat.cast_nonneg _) (obtain_remainder α)
  have h_log_ge_two_2 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have h1 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (q2_le_q α)
    have h2 := Real.log_le_log (hpos (q₂ α)) h1
    linarith [hq α]
  have log_ceil_le_cubed : ∀ α, Real.log (q₃ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q₃ α)) (h_q3_le_q2 α)).trans (h_log_ge_two_2 α)
  have h_zc_le_log : ∀ α, zc ≤ Real.log (q₂ α) := fun α =>
    (h_deriv_arg α).trans (Real.log_le_log (hpos (q₃ α)) (h_q3_le_q2 α))
  have h_log_bound_123 : ∀ α, Real.log (Q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [(hQ α).2]
  have h_log_eq : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_log_bound_123 α).trans hU
  have h_q_lower_bound : ∀ α, (q₂ α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (hcast 4 (Nat.cast_nonneg _) (q2_le_q α)) (pow_nonneg valuation_subring_integral.le _)) (h_mem_3 α)
  have q3_scaled_bound : ∀ α, (q₃ α : ℝ) * sc.T ^ cc ≤ q₂ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (h_span_exists ((le_max_right tuple_x cc).trans (le_max_left _ _))) (Nat.cast_nonneg _)) (obtain_remainder α)
  have h_valid_preserved : ∀ X : σ → grid_function_type, (∀ α, (X α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → ∀ α, (cap_threshold θ X α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
    intro X hX α
    have h_theta_param_2 := hX α
    simp only [grid_function_type.valid_encoding_structure_conditional_midpoint_protocol] at h_theta_param_2 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h_theta_param_2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      simp only [cap_threshold]
      exact min_le_min_right _ (h1 k hij)
    · intro j k
      simp only [cap_threshold]
      exact (min_le_left _ _).trans (h2 j k)
    · intro j k hj
      simp only [cap_threshold, h3 j k hj]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
    · intro j k kernel_nonzero_2
      apply h4 j k
      intro h0
      apply kernel_nonzero_2
      simp only [cap_threshold, h0]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  have valid_encoding := h_valid_preserved P' map_nonzero
  have h_approx_bound_16 : ∀ α, (fun j μ => approx_bound_fn h η K α j μ - θ) = approx_bound_fn h η P α := by
    intro α; funext j μ
    simp only [approx_bound_fn, grid_function_type.iterative_join]
    split_ifs
    · exact hKP α j _
    · exact zero_tsub θ
  have approx_bound_eq : ∀ α, (fun j μ => approx_bound_fn h η P' α j μ - θ) = approx_bound_fn h η P α := by
    intro α; funext j μ
    simp only [approx_bound_fn, grid_function_type.iterative_join]
    split_ifs
    · exact h_witness_39 α j _
    · exact zero_tsub θ
  have h_bound_eq_min : ∀ (X : σ → grid_function_type) α, approx_bound_fn h η (cap_threshold θ X) α = fun j μ => min (approx_bound_fn h η X α j μ) θ := by
    intro X α; funext j μ
    simp only [approx_bound_fn, grid_function_type.iterative_join, cap_threshold]
    split_ifs
    · rfl
    · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm
  have indicator_bound_triple := h_bound_eq_min P'
  have h_approx_nonempty_4 : ∀ α, Nonempty (w.field_sieve_data sc (Q α) (approx_bound_fn h η P' α)) := fun α =>
    (hsup _ (map_nonzero α)).1 (Q α) (hQ α).1 (h_log_bound_123 α)
  have h_approx_nonempty_2 : ∀ α, Nonempty (w.field_sieve_data sc (Q α) (fun j μ => min (approx_bound_fn h η P' α j μ) θ)) := fun α => by
    rw [← indicator_bound_triple α]; exact (hsup _ (valid_encoding α)).1 (Q α) (hQ α).1 (h_log_bound_123 α)
  have h_approx_nonempty : ∀ α, Nonempty (w.field_sieve_data sc (Q α) (fun j μ => approx_bound_fn h η P' α j μ - θ)) := fun α => by
    rw [approx_bound_eq α]; exact (hsup _ (result_x α)).1 (Q α) (hQ α).1 (h_log_bound_123 α)
  have log_n_bounds : ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : structure_with_cell_distance_bound w sc n (fun j μ => min (approx_bound_fn h η P' α j μ) θ), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro α n _ h1 h2
    rw [← indicator_bound_triple α]
    exact (hsup _ (valid_encoding α)).2 n h1 h2
  have hex' : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (q₂ α) (approx_bound_fn h η P' α), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := fun α =>
    (hsup _ (map_nonzero α)).2 (q₂ α) (h_zc_le_log α) (h_log_ge_two_2 α)
  choose ζ' hζ' using hex'
  have c1_e_nonzero : 0 < zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_pos_of_pos valuation_subring_integral _
  have half_pow_sq : Real.sqrt (∑ _α : σ, zmod_equidistribution_main.sieve_decay_power sc 4 ^ 2) = zmod_equidistribution_main.sieve_decay_power sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq c1_e_nonzero.le, mul_comm]
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have valid_encoding_implies : ∀ X : σ → grid_function_type, (∀ α, (X α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) →
      ∀ α, grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) m k₀ k₁ := by
    intro X hX α
    have h_theta_param_2 := hX α
    simp only [grid_function_type.valid_encoding_structure_conditional_midpoint_protocol] at h_theta_param_2 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h_theta_param_2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
    · intro j k
      have hp := h2 j k
      have hm : min (X α j k) θ ≤ 1 := (min_le_left _ _).trans hp
      calc (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
        _ = 1 := by norm_num
    · intro j k hj
      simp [h3 j k hj, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
    · intro j k kernel_nonzero_2
      apply h4 j k
      intro h0
      apply kernel_nonzero_2
      simp [h0, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have h_iterative_join_eq : ∀ (X : σ → grid_function_type) α, grid_function_type.iterative_join (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (approx_bound_fn h η X α + fun j μ => min (approx_bound_fn h η X α j μ) θ) := by
    intro X α; funext j μ
    simp only [grid_function_type.iterative_join, approx_bound_fn, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp [min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have h_valid_encoding_4 := valid_encoding_implies P' map_nonzero
  have h_approx_set := h_iterative_join_eq P'
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q' α) (approx_bound_fn h η K α)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) (fun m μ => min (approx_bound_fn h η K α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q' α) (fun m μ => approx_bound_fn h η K α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q' α)
          ((1 / 2 : ℝ≥0) • (approx_bound_fn h η K α + fun m μ => min (approx_bound_fn h η K α m μ) θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hsup _ (h_holds_free_eval α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_⟩
    · rw [← h_bound_eq_min K α]; exact (hsup _ (h_valid_preserved K h_holds_free_eval α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [h_approx_bound_16 α]; exact (hsup _ (result_x α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← h_iterative_join_eq K α]; exact (hsup _ (valid_encoding_implies K h_holds_free_eval α)).1 (Q' α) (hQ' α).1 (hQ' α).2
  have h_log_range : ∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc q' (fun m μ => min (approx_bound_fn h η K α m μ) θ), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro q' _ h1 h2 α
    rw [← h_bound_eq_min K α]
    exact (hsup _ (h_valid_preserved K h_holds_free_eval α)).2 q' (linarith_step.trans h1) h2
  have upper_bound_log_2 : lo + ((mv_poly_add_coeff : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc : (mv_poly_add_coeff : ℝ) ≤ ((max (max tuple_x cc) mv_poly_add_coeff : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have := mul_le_mul_of_nonneg_right hc h_log_abs_norm
    linarith
  have log_coeff_bound : ((mv_poly_add_coeff : ℝ) + 30) * Real.log sc.T ≤ U := by
    obtain ⟨α⟩ := (inferInstance : Nonempty σ)
    have hc : (mv_poly_add_coeff : ℝ) ≤ ((max (max tuple_x cc) mv_poly_add_coeff : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h1 : sc.T ^ (max (max tuple_x cc) mv_poly_add_coeff) ≤ (q₂ α : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg valuation_subring_integral.le _)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q₃ α)))) (obtain_remainder α)
    have h2 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (q2_le_q α)
    have h3 : Real.log (sc.T ^ (max (max tuple_x cc) mv_poly_add_coeff)) ≤ Real.log (q α) :=
      Real.log_le_log (pow_pos valuation_subring_integral _) (h1.trans h2)
    rw [Real.log_pow] at h3
    have := mul_le_mul_of_nonneg_right hc h_log_abs_norm
    linarith [hq α]
  have h_ca_apply := hca (p := approx_bound_fn h η K) hT hσ hU hθ upper_bound_log_2 log_coeff_bound u hex h_log_range h_valuation_iff
  have approx_bound_eq_2 : (fun α j μ => approx_bound_fn h η K α j μ - θ) = approx_bound_fn h η P := by
    funext α; exact h_approx_bound_16 α
  have valuation_subring_cond_2 : zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) (scale_tower θ u) lo (U - 10 * Real.log sc.T) (δ + 3 * zmod_equidistribution_main.sieve_decay_power sc 4) :=
    approx_bound_eq_2 ▸ h_ca_apply
  have h_witt_congruence_4 : ∀ α (h_shifted_approx_struct : structure_with_cell_distance_bound w sc (q₂ α) (approx_bound_fn h η P α)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_shifted_approx_struct →
      corner_distance_structure (scale_tower θ (ζ' α).toapproximation_data_field_sieve_construction) h_shifted_approx_struct.toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 4) := by
    intro α
    set N : ℕ := ⌈sc.T ^ 10⌉₊ with hN
    have hN1 : sc.T ^ 10 ≤ (N : ℝ) := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ 2 * sc.T ^ 10 := by
      have := Nat.ceil_lt_add_one (pow_nonneg valuation_subring_integral.le 10 : (0 : ℝ) ≤ sc.T ^ 10)
      linarith [t_pow_le_truncation 10]
    have h_pos_n : 0 < N := Nat.ceil_pos.mpr (pow_pos valuation_subring_integral 10)
    haveI : NeZero (Q α * N) := ⟨Nat.mul_ne_zero (NeZero.ne _) h_pos_n.ne'⟩
    have h_log_height_nonneg_2 := hpos (Q α)
    have h_intro_20 : (0 : ℝ) < N := by exact_mod_cast h_pos_n
    have h_q_t_bound : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hN1 h_log_height_nonneg_2.le
    have log_bound_26 : Real.log (N : ℝ) ≤ Real.log 2 + 10 * Real.log sc.T := by
      calc Real.log (N : ℝ) ≤ Real.log (2 * sc.T ^ 10) := Real.log_le_log h_intro_20 hN2
        _ = Real.log 2 + 10 * Real.log sc.T := by
          rw [Real.log_mul (by norm_num) (pow_pos valuation_subring_integral 10).ne', Real.log_pow]; push_cast; ring
    have h_log_two_le : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) iterated_tower_bounds_2
    have h_log_linear_relation : Real.log ((Q α * N : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
      rw [Nat.cast_mul, Real.log_mul h_log_height_nonneg_2.ne' h_intro_20.ne']
      linarith [(hQ α).2]
    have lo_log_bound : lo ≤ Real.log ((Q α * N : ℕ) : ℝ) := by
      have one_le_n : (1 : ℝ) ≤ N := by exact_mod_cast h_pos_n
      rw [Nat.cast_mul, Real.log_mul h_log_height_nonneg_2.ne' h_intro_20.ne']
      linarith [(hQ α).1, Real.log_nonneg one_le_n]
    have approximation_nonempty : Nonempty (w.field_sieve_data sc (Q α * N) (approx_bound_fn h η P' α)) :=
      (hsup _ (map_nonzero α)).1 (Q α * N) lo_log_bound h_log_linear_relation
    have h_approx_nonempty_3 : Nonempty (w.field_sieve_data sc (Q α * N) (fun j μ => min (approx_bound_fn h η P' α j μ) θ)) := by
      rw [← indicator_bound_triple α]; exact (hsup _ (valid_encoding α)).1 (Q α * N) lo_log_bound h_log_linear_relation
    have hfH : Nonempty (w.field_sieve_data sc (Q α)
        ((1 / 2 : ℝ≥0) • (approx_bound_fn h η P' α + fun j μ => min (approx_bound_fn h η P' α j μ) θ))) := by
      rw [← h_approx_set α]; exact (hsup _ (h_valid_encoding_4 α)).1 (Q α) (hQ α).1 (h_log_bound_123 α)
    have h_card_mul_le : ∃ h_cell_distance_bound : structure_with_cell_distance_bound w sc (q₂ α)
        ((1 / 2 : ℝ≥0) • (approx_bound_fn h η P' α + fun j μ => min (approx_bound_fn h η P' α j μ) θ)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound := by
      rw [← h_approx_set α]; exact (hsup _ (h_valid_encoding_4 α)).2 (q₂ α) (h_zc_le_log α) (h_log_ge_two_2 α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => approx_bound_fn h η P' α j μ - θ) = b →
        ∀ h_shifted_approx_struct : structure_with_cell_distance_bound w sc (q₂ α) b, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_shifted_approx_struct → corner_distance_structure (scale_tower θ (ζ' α).toapproximation_data_field_sieve_construction) h_shifted_approx_struct.toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 4) := by
      intro b hb h_shifted_approx_struct h_range_base
      subst hb
      obtain ⟨h_cell_bound_b, h_transitive⟩ := log_n_bounds α (q₂ α) (h_zc_le_log α) (h_log_ge_two_2 α)
      exact hcc (w := w) (sc := sc) (q := q₂ α) (q' := q₃ α) (Q := Q α) (a := approx_bound_fn h η P' α) (θ := θ)
        hT hθ (decay_bound_2 α) (q3_scaled_bound α) (h_q_lower_bound α) (h_log_eq α) (h_approx_nonempty_4 α) (h_approx_nonempty_2 α) (h_approx_nonempty α)
        (log_n_bounds α (q₃ α) (h_deriv_arg α) (log_ceil_le_cubed α)) (Q₂ := Q α * N) h_q_t_bound (h_log_linear_relation.trans hU) approximation_nonempty h_approx_nonempty_3 hfH h_card_mul_le
        (hζ' α) h_transitive h_range_base
    exact key _ (approx_bound_eq α)
  have h_zmod_eq_dist : ∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (q₂ α) (approx_bound_fn h η P α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add (scale_tower θ u) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
        ((δ' + 4 * zmod_equidistribution_main.sieve_decay_power sc 4) * Real.sqrt (Fintype.card σ)) := by
    intro ζ hζ
    have h1 := le_truncation (hle ζ' hζ') θ
    have box_extension_bound : corner_distance_structure (scale_tower θ (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
        (zmod_equidistribution_main.sieve_decay_power sc 4 * Real.sqrt (Fintype.card σ)) := by
      intro X hX
      rw [product_distribution_commutes θ (fun α => (ζ' α).toapproximation_data_field_sieve_construction) X hX, ← half_pow_sq]
      exact (corner_distance_structure.iInf_mem_x (e := fun _ => zmod_equidistribution_main.sieve_decay_power sc 4) fun α => h_witt_congruence_4 α (ζ α) (hζ α)) X hX
    refine le_monotone_in_delta (le_approximate_triangle_y h1 box_extension_bound) ?_
    have h0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 * Real.sqrt (Fintype.card σ) := mul_nonneg c1_e_nonzero.le (Real.sqrt_nonneg _)
    have e : (δ' + 4 * zmod_equidistribution_main.sieve_decay_power sc 4) * Real.sqrt (Fintype.card σ) =
        δ' * Real.sqrt (Fintype.card σ) + 4 * (zmod_equidistribution_main.sieve_decay_power sc 4 * Real.sqrt (Fintype.card σ)) := by ring
    rw [e]
    linarith
  have h_nonneg_54 : 0 < radius_val := lt_of_lt_of_le (one_div_pos.mpr (by linarith [sieve_card_bound.h_height_lower_bound_2])) sieve_card_bound.delta_lower_bound
  have l_pos : 0 ≤ 1 + Real.log (s / radius_val) := by
    have h1 : 1 ≤ s / radius_val := (one_le_div h_nonneg_54).mpr (le_trans sieve_card_bound.delta_le_one_3 hs1)
    have := Real.log_nonneg h1
    linarith
  have h_theta_le_bound_2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  have hp1 : 0 ≤ (θ : ℝ) * s * (1 + Real.log (s / radius_val)) := mul_nonneg (mul_nonneg h_siegel_exists (by linarith)) l_pos
  have hp2 : 0 ≤ s * (1 + Real.log (s / radius_val)) := mul_nonneg (by linarith) l_pos
  have inverse_complexity_factor : 20 * ((θ : ℝ) + 1) * s * (1 + Real.log (s / radius_val)) =
      20 * ((θ : ℝ) * s * (1 + Real.log (s / radius_val))) + 20 * (s * (1 + Real.log (s / radius_val))) := by ring
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * s * (1 + Real.log (s / radius_val)) + 1 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / radius_val)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / radius_val))) := by ring
    linarith
  have map_r_eq_s : 0 ≤ S₁ ^ 6 * Real.log diophantine_approximation_data_diophantine_homogeneous_fraction :=
    mul_nonneg (pow_nonneg (by linarith [sieve_card_bound.h_height_lower_bound_2]) _) (Real.log_nonneg (by linarith [sieve_card_bound.s_lower_bound_2]))
  have hD : D ≤ diophantine_approximation_data_diophantine_homogeneous_fraction / 10 ^ 9 := by linarith
  have hH : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ s ^ 2 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    exact h_log_inverse_eq
  have h_insert_map_eq := predicate_theta_transform_bound sieve_card_bound θ (h_theta_le_bound_2.trans (by linarith)) hs1 hsS hH hR hR' hD log_height_rational_bound
  have h_remainder_12 : sc.e ≤ (sc.T ^ tuple_x)⁻¹ := le_trans he (inv_anti₀ (pow_pos valuation_subring_integral _) (h_span_exists ((le_max_left tuple_x cc).trans (le_max_left _ _))))
  have hRb : R + 20 * θ * s * (1 + Real.log (s / radius_val)) + 1 + 20 * s * (1 + Real.log (s / radius_val)) + 2 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / radius_val)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / radius_val))) := by ring
    have eval_rename_sum_inr_eq_aeval_map : 20 * s * (1 + Real.log (s / radius_val)) = 20 * (s * (1 + Real.log (s / radius_val))) := by ring
    linarith
  have h_zeta_root : zeta_root_condition w sc h η m k₀ k₁ lo (U - 10 * Real.log sc.T + 30 * Real.log sc.T) zc := by
    intro X hX
    exact ⟨fun Q' _ h1 h2 => (hsup X hX).1 Q' h1 (by linarith), fun q' _ h1 h2 => (hsup X hX).2 q' h1 (by linarith)⟩
  have b_in_k0 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hqb : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U - 10 * Real.log sc.T := fun α => by
    linarith [hq α]
  have hQb : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
    fun α => ⟨(hQ α).1, by linarith [(hQ α).2]⟩
  obtain ⟨st, st_existence, h_st_result⟩ := hcb (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (P := P) (q := q) (q₂ := q₂) (q'' := q'') (Q := Q)
    (R := R + 20 * θ * s * (1 + Real.log (s / radius_val)) + 1) (D := D + S₁ ^ 6 * Real.log diophantine_approximation_data_diophantine_homogeneous_fraction)
    (o := o + (2 * θ + 3) * radius_val) (δ := δ + 3 * zmod_equidistribution_main.sieve_decay_power sc 4) (δ' := δ' + 4 * zmod_equidistribution_main.sieve_decay_power sc 4) (S := S) (Λ := Λ)
    (e₀ := e₀) (diophantine_approximation_data_diophantine_homogeneous_fraction := diophantine_approximation_data_diophantine_homogeneous_fraction) (S₁ := S₁) (radius_val := radius_val) (height_cardinality_instances := height_cardinality_instances) (s := s)
    (scale_tower θ u) hT h_remainder_12 h_zeta_root result_x hσ sc_reaches_one_le h_sc_reaches gram_det_result b_in_k0 hqb h_arg q2_le_q h_final_condition h_mem_3 hQb h_insert_map_eq valuation_subring_cond_2 h_red h_zmod_eq_dist
    (translation_preserves_property θ infimum_related_value) sieve_card_bound hs1 hsS h_log_inverse_eq hRb h_last_hyp_2
  have binom_double_le_succ_inst : zmod_equidistribution_main.sieve_decay_level3 sc ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_level3 zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have valuation_subring_cond : zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * zmod_equidistribution_main.sieve_decay_power sc 4) := by
    intro Q' _ h1 h2 J
    have h2' : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
      fun α => ⟨(h2 α).1, by linarith [(h2 α).2]⟩
    exact le_monotone_in_delta (h_st_result Q' h1 h2' J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨{ ζ := st.ζ, good := st.good, y := st.y, rat := ?_, Z_satisfies_relation := st.Z_satisfies_relation }, st_existence, valuation_subring_cond⟩
  have hr := st.rat
  convert hr using 1 <;> ring

end spectral_character_approximation.main_sieve_estimate
