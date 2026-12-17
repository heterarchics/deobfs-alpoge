module
public import Proofs.height_approximation_data
public import Proofs.bilinear_form_entropy_bound
public import Proofs.coefficient_nnreal_shift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals additive_combinatorics_sieve.entropy_bilinear_form_identities

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D)


theorem main_additive_combinatorics_sieve (hw : prime_interval_and_condition_prop) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (height_pair_approximation_data automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  classical
  have height_of_finite_family_nonneg : 0 < t := h.good_state_pos
  have hpos : ∀ μ ∈ support_interval p, 0 < μ := fun μ hμ => one_pos.trans (spectrum_member_strict_bounds hw hμ).1
  have h_log_le_pj : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hng : (i₀ : ℝ) + 3 ≤ n := by
    have h1 := h.h_threshold_2
    have h2 : 0 < 1 / (2 * e) := by have := h.chain_edge_lengths_positive; positivity
    linarith
  have hi₀ : i₀ ≤ n := by exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)] : (1 : ℝ) ≤ n)
  set tt : ℝ≥0 := t.toNNReal with tt_def
  have h_norm_sq_nonneg : (tt : ℝ) = t := Real.coe_toNNReal t height_of_finite_family_nonneg.le
  obtain ⟨hpS, q_in_set, x_eq_phi_zero, h_eval_nonzero_3⟩ := for_pS_and_helpers h
  obtain ⟨-, -, imag_lower_bound, -⟩ := for_shifted_and_truncated h
  obtain ⟨b_bound_2, h_abs_le⟩ := for_composite_functions h
  obtain ⟨h_a_le_l, supported_by_k_3, h_w_le_m, haN⟩ := measurable_bounded_integrals.four_sequences_satisfy_property h
  have hom : decreasing_truncated_sequence_prop n om := monotone_step_function h.iterative_join hi₀
  obtain ⟨transfer_data_structure_weight_decomposition_proximity, hBc⟩ := imag_lower_bound.2.1
  obtain ⟨positive_dot_set, d_pow_d_pos⟩ := hpS.2.1
  have sc_t_pow_le_t : ∀ μ, (measurable_bounded_integrals.t_pow_r_eq t μ : ℝ) ≤ t := fun μ => by
    simp only [measurable_bounded_integrals.t_pow_r_eq, Real.coe_toNNReal']; exact max_le (min_le_right _ _) height_of_finite_family_nonneg.le
  have t_pow_le_tt : ∀ μ, measurable_bounded_integrals.t_pow_r_eq t μ ≤ tt := fun μ => Real.toNNReal_le_toNNReal (min_le_right _ _)
  have sc_t_pow_le_mu : ∀ μ ∈ support_interval p, (measurable_bounded_integrals.t_pow_r_eq t μ : ℝ) ≤ μ := fun μ hμ => by
    simp only [measurable_bounded_integrals.t_pow_r_eq, Real.coe_toNNReal']; exact max_le (min_le_left _ _) (hpos μ hμ).le
  have sc_t_pow_nnreal_measurable : Measurable (measurable_bounded_integrals.t_pow_r_eq t) := (measurable_id.min measurable_const).real_toNNReal
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ μ, 0 < μ → t * sequence_construction_and_weighted_identities.property_z_monotone_in_R t μ = min μ t := fun μ hμ => by
    simp only [sequence_construction_and_weighted_identities.property_z_monotone_in_R, capped_ratio, max_eq_left hμ.le]
    rw [mul_min_of_nonneg _ _ height_of_finite_family_nonneg.le, mul_one, mul_div_cancel₀ _ height_of_finite_family_nonneg.ne', min_comm]
  have h_growth_bound_2 : ∀ μ, 0 ≤ sequence_construction_and_weighted_identities.property_z_monotone_in_R t μ := fun μ => by
    simp only [sequence_construction_and_weighted_identities.property_z_monotone_in_R, capped_ratio]; exact le_min zero_le_one (div_nonneg (le_max_right _ _) height_of_finite_family_nonneg.le)
  have hτ1 : ∀ m, ∀ μ ∈ support_interval p, ((pS t lam e om n m μ - q_sequence t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hp, hq, -⟩ := pS_and_helpers_equal_reference_quantities h (hpos μ hμ) m
    have h1 := langlands_T_sequence_bounds.le_inv_T_pow4 (holds_sequence_construction_and_weighted_identities h (hpos μ hμ)) m
    have h2 := h_growth_bound_2 μ
    have h3 : pS t lam e om n m μ ≤ q_sequence t lam e om n m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [hp, hq]; unfold langlands_T_sequence_bounds.p; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have h_q_sequence_bound : ∀ m, ∀ μ ∈ support_interval p, q_sequence t lam e om n m μ ≤ pS t lam e om n m μ :=
    fun m μ hμ => (interlacing_bounds h m (hpos μ hμ)).1.1
  have hb_upper_bound_by_iterated_power : ∀ m, ∀ μ ∈ support_interval p, base_error_term e om m μ ≤ composition_measurable_bounded_integrals t lam e om m μ :=
    fun m μ hμ => (interlacing_bounds h m (hpos μ hμ)).2.2.2.1
  have hb1 : ∀ m, ∀ μ ∈ support_interval p, ((composition_measurable_bounded_integrals t lam e om m μ - base_error_term e om m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hX, hY⟩ := pairwise_reduction_identity t lam e om m μ
    obtain ⟨h1, h2⟩ := langlands_T_sequence_bounds.difference_bounded_by_max_expression (holds_sequence_construction_and_weighted_identities h (hpos μ hμ)) m
    have h3 : composition_measurable_bounded_integrals t lam e om m μ ≤ base_error_term e om m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast
      simp only [composition_measurable_bounded_integrals, base_error_term]; rw [hX, hY]; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have h_sum_bound_4 : ∀ R : ℝ, R ≤ n * (t * 1 * Real.log p) →
      4 * n * (N'.card : ℝ)⁻¹ * R + δ ≤ t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) := by
    intro R hR
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have h1 : (n : ℝ) * R ≤ t * M ^ 2 := by
      calc (n : ℝ) * R ≤ n * (n * (t * 1 * Real.log p)) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)
        _ = t * (n * (n * Real.log p)) := by ring
        _ ≤ t * (M * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul hn hnp (mul_nonneg (Nat.cast_nonneg n) h_log_le_pj) (by linarith)) height_of_finite_family_nonneg.le
        _ = t * M ^ 2 := by ring
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ t * M ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ t * M ^ 2), mul_le_mul_of_nonneg_right h2 hδ.le]
  have last_component_5 : ∀ g : ℝ, g ≤ n * (1 * 1 * Real.log p) →
      (N'.card : ℝ)⁻¹ * √(2 * g) + δ ≤ 10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ) := by
    intro g hg
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h1 : √(2 * g) ≤ 10 * M ^ 2 := by
      calc √(2 * g) ≤ √((10 * M ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 10 * M ^ 2 := Real.sqrt_sq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_right hM2 hδ.le]
  have h_mem_graded_ideal : inner_product_of_Z_up p n (pS t lam e om n - q_sequence t lam e om n) (pS t lam e om n - q_sequence t lam e om n) ≤
      n * (1 * 1 * Real.log p) := summed_bilinear_form_bound zero_le_one zero_le_one hτ1 hτ1
  have hgb : inner_product_of_Z_up p n (composition_measurable_bounded_integrals t lam e om - base_error_term e om) (composition_measurable_bounded_integrals t lam e om - base_error_term e om) ≤
      n * (1 * 1 * Real.log p) := summed_bilinear_form_bound zero_le_one zero_le_one hb1 hb1
  let m_mu_map : ℕ → ℝ → ℝ≥0 := fun m μ =>
    if q_sequence t lam e om n m μ < pS t lam e om n m μ then tt * (w_sequence t lam e om n m μ - sequence_x t lam e om n m μ) else 0
  have h_q_lt_ps_implies : ∀ m μ, q_sequence t lam e om n m μ < pS t lam e om n m μ → m < n := by
    intro m μ hlt
    by_contra hm
    rw [hpS.2.2.2 m (not_lt.1 hm)] at hlt
    exact (not_lt_zero hlt)
  have h_rho_cond : ∀ m, ∀ μ ∈ support_interval p, (m_mu_map m μ : ℝ) ≤ min μ t := by
    intro m μ hμ
    have hμ0 := hpos μ hμ
    by_cases hlt : q_sequence t lam e om n m μ < pS t lam e om n m μ
    · have hm := h_q_lt_ps_implies m μ hlt
      obtain ⟨hp, hq, hx, -⟩ := pS_and_helpers_equal_reference_quantities h hμ0 m
      obtain ⟨h_witness_38, h_x_bound, -⟩ := hx hm
      have hxy := (interlacing_bounds h m hμ0).2.1.1
      have hτ : 0 < langlands_T_sequence_bounds.delta_i e (sequence_construction_and_weighted_identities.property_z_monotone_in_R t μ) (sequence_construction_and_weighted_identities.real_to_complex lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) m := by
        have : (q_sequence t lam e om n m μ : ℝ) < pS t lam e om n m μ := by exact_mod_cast hlt
        rw [hp, hq] at this; unfold langlands_T_sequence_bounds.p at this; linarith
      obtain ⟨-, hd⟩ := langlands_T_sequence_bounds.positivity_implies_equality_and_bound (holds_sequence_construction_and_weighted_identities h hμ0) m hm hτ
      have complex_sign_to_zmod2 : (m_mu_map m μ : ℝ) = t * ((w_sequence t lam e om n m μ : ℝ) - sequence_x t lam e om n m μ) := by
        simp only [m_mu_map, hlt, ↓reduceIte]; push_cast [NNReal.coe_sub hxy, h_norm_sq_nonneg]; ring
      rw [complex_sign_to_zmod2, ← implies_hecke_eigenvec_and_sl2_triple_3 μ hμ0, h_witness_38, h_x_bound]
      unfold langlands_T_sequence_bounds.d at hd
      exact mul_le_mul_of_nonneg_left hd height_of_finite_family_nonneg.le
    · simp only [m_mu_map, hlt, ↓reduceIte, NNReal.coe_zero]; exact le_min hμ0.le height_of_finite_family_nonneg.le
  have measurable_fn : ∀ m, Measurable (m_mu_map m) := fun m =>
    Measurable.ite (measurableSet_lt (q_in_set.1 m) (hpS.1 m))
      (measurable_const.mul ((x_eq_phi_zero.1 m).sub (h_eval_nonzero_3.1 m))) measurable_const
  let lift_to_q_module_via_pi : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • inverse_matrix_is_positive t lam e om n else tt • w_sequence t lam e om n
  let vec_to_int : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • recurrence_seq t lam e om n else tt • sequence_x t lam e om n
  let sc_t_pow_fn : Bool → ℕ → ℝ → ℝ≥0 := fun j m => bif j then measurable_bounded_integrals.t_pow_r_eq t else m_mu_map m
  have h_q_lt_ps : ∀ j m, ∀ μ ∈ support_interval p, q_sequence t lam e om n m μ < pS t lam e om n m μ →
      vec_to_int j m μ + sc_t_pow_fn j m μ ≤ lift_to_q_module_via_pi j m μ := by
    intro j m μ hμ hlt
    have hμ0 := hpos μ hμ
    have hm := h_q_lt_ps_implies m μ hlt
    cases j
    · show tt * sequence_x t lam e om n m μ + m_mu_map m μ ≤ tt * w_sequence t lam e om n m μ
      have hxy := (interlacing_bounds h m hμ0).2.1.1
      simp only [m_mu_map, hlt, ↓reduceIte]
      rw [← mul_add, add_tsub_cancel_of_le hxy]
    · show tt * recurrence_seq t lam e om n m μ + measurable_bounded_integrals.t_pow_r_eq t μ ≤ tt * inverse_matrix_is_positive t lam e om n m μ
      obtain ⟨-, -, hx, ha⟩ := pS_and_helpers_equal_reference_quantities h hμ0 m
      have hc := (hx hm).2.2.2.2
      have haS := ha hm.le
      have hτ := langlands_T_sequence_bounds.le_inv_T_pow4 (holds_sequence_construction_and_weighted_identities h hμ0) m
      have h_frobenius_eval : inverse_matrix_is_positive t lam e om n m μ = truncated_a_prime t lam e om n m μ := by simp [inverse_matrix_is_positive, hm]
      have hr : (measurable_bounded_integrals.t_pow_r_eq t μ : ℝ) = min μ t := by
        simp only [measurable_bounded_integrals.t_pow_r_eq, Real.coe_toNNReal']; exact max_eq_left (le_min hμ0.le height_of_finite_family_nonneg.le)
      rw [← NNReal.coe_le_coe]; push_cast
      rw [h_frobenius_eval, h_norm_sq_nonneg, hc, haS, hr, ← implies_hecke_eigenvec_and_sl2_triple_3 μ hμ0]
      have := mul_le_mul_of_nonneg_left hτ height_of_finite_family_nonneg.le
      simp only [langlands_T_sequence_bounds.a', langlands_T_sequence_bounds.c', langlands_T_sequence_bounds.p]
      nlinarith
  have h_bound_or : ∀ j, (∃ t0 : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, sc_t_pow_fn j m μ ≤ t0 ∧ t0 ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ := by
    intro j
    cases j
    · right
      intro m μ hμ
      have hi := (interlacing_bounds h m (hpos μ hμ)).2.1
      exact ⟨mul_le_mul_of_nonneg_left hi.1 (by positivity), mul_le_mul_of_nonneg_left hi.2 (by positivity)⟩
    · left
      refine ⟨tt, fun m μ hμ => ⟨t_pow_le_tt μ, ?_⟩⟩
      show tt ≤ tt * inverse_matrix_is_positive t lam e om n (n - 1) μ
      have hμ0 := hpos μ hμ
      have hlt : n - 1 < n := by omega
      obtain ⟨hp, hq, -, ha⟩ := pS_and_helpers_equal_reference_quantities h hμ0 (n - 1)
      have zero_character_bounded_denominator := (langlands_T_sequence_bounds.q_p_chain_of_inequalities (holds_sequence_construction_and_weighted_identities h hμ0) (n - 1)).1
      have h1 : 1 ≤ inverse_matrix_is_positive t lam e om n (n - 1) μ := by
        have h_frobenius_eval : inverse_matrix_is_positive t lam e om n (n - 1) μ = truncated_a_prime t lam e om n (n - 1) μ := by simp [inverse_matrix_is_positive, hlt]
        rw [h_frobenius_eval, ← NNReal.coe_le_coe, ha hlt.le]
        simp only [langlands_T_sequence_bounds.a', sequence_construction_and_weighted_identities.cast_om_to_real, NNReal.coe_one]
        have := (om (n - 1) μ).2
        linarith
      exact le_mul_of_one_le_right (by positivity) h1
  obtain ⟨η₁, h_compatibility, h_fixed, h_bound_115, eta_positivity, hpos₁, h_aux_bound_5, h_eta_bound_4, q1_nat_degree⟩ :=
    cone_main_existence_bound_cone_evaluation_decomposition_3 automorphic_data_structure_automorphic_equivariance_bounds hw hN' (A := pS t lam e om n) (C := q_sequence t lam e om n) hpS q_in_set
      (fun m μ hμ => (interlacing_bounds h m (hpos μ hμ)).1) hE hδ lift_to_q_module_via_pi vec_to_int sc_t_pow_fn
      (fun j => by cases j; exacts [smooth_family_scalar_multiple x_eq_phi_zero tt, smooth_family_scalar_multiple haN tt])
      (fun j => by cases j; exacts [smooth_family_scalar_multiple h_eval_nonzero_3 tt, smooth_family_scalar_multiple imag_lower_bound tt])
      (fun j m => by
        cases j
        exacts [⟨measurable_fn m, fun μ hμ => (h_rho_cond m μ hμ).trans (min_le_left _ _)⟩, ⟨sc_t_pow_nnreal_measurable, sc_t_pow_le_mu⟩])
      h_q_lt_ps h_bound_or
  have base_error_term_bound : ∀ (_ : Unit) m, ∀ μ ∈ support_interval p, base_error_term e om m μ < composition_measurable_bounded_integrals t lam e om m μ →
      scaled_om t om m μ + measurable_bounded_integrals.t_pow_r_eq t μ ≤ scaled_om_plus_one_truncated t om n m μ := by
    intro _ m μ _ hlt
    have hm : m < n := by
      by_contra hm
      rw [show composition_measurable_bounded_integrals t lam e om m = 0 from b_bound_2.2.2.2 m (not_lt.1 hm)] at hlt
      exact not_lt_zero hlt
    calc scaled_om t om m μ + measurable_bounded_integrals.t_pow_r_eq t μ ≤ tt * om m μ + tt := add_le_add le_rfl (t_pow_le_tt μ)
      _ = scaled_om_plus_one_truncated t om n m μ := by simp [scaled_om_plus_one_truncated, hm, mul_add, tt]
  obtain ⟨η₂, fiber_finite, h_fixed_result, eta2_bound, h_eta2_exists, hpos₂, obtain_eta_prop, companion_root_prop, h_total_degree_2⟩ :=
    cone_main_existence_bound_cone_evaluation_decomposition_3 automorphic_data_structure_automorphic_equivariance_bounds hw hN' (A := composition_measurable_bounded_integrals t lam e om) (C := base_error_term e om) (J := Unit) b_bound_2 h_abs_le
      (fun m μ hμ => (interlacing_bounds h m (hpos μ hμ)).2.2.2) hE hδ
      (fun _ => scaled_om_plus_one_truncated t om n) (fun _ => scaled_om t om) (fun _ _ => measurable_bounded_integrals.t_pow_r_eq t)
      (fun _ => h_a_le_l) (fun _ => supported_by_k_3) (fun _ _ => ⟨sc_t_pow_nnreal_measurable, sc_t_pow_le_mu⟩) base_error_term_bound
      (fun _ => Or.inl ⟨tt, fun m μ _ => ⟨t_pow_le_tt μ, by
        show tt ≤ scaled_om_plus_one_truncated t om n (n - 1) μ
        rw [show scaled_om_plus_one_truncated t om n (n - 1) μ = tt * (om (n - 1) μ + 1) from by simp [scaled_om_plus_one_truncated, (by omega : n - 1 < n), tt]]
        exact le_mul_of_one_le_right (by positivity) le_add_self⟩⟩)
  refine ⟨⟨⟨η₁, h_compatibility, h_fixed, fun s => (h_bound_115 s).trans (last_component_5 _ h_mem_graded_ideal), eta_positivity, hpos₁, h_aux_bound_5, h_eta_bound_4⟩,
    ⟨η₂, fiber_finite, h_fixed_result, fun s => (eta2_bound s).trans (last_component_5 _ hgb), h_eta2_exists, hpos₂, obtain_eta_prop, companion_root_prop⟩, ?_, ?_, ?_⟩⟩
  · intro s hs L L' hF
    have h_reg_cond := pair_preserves_property hE hF
    have key := q1_nat_degree {s} (Finset.disjoint_singleton_left.2 hs) (fun _ => true) (fun _ => L) (fun _ => L')
      (fun v boolean_component_weight => by rw [Finset.mem_singleton.1 boolean_component_weight]; exact hF)
    simp only [Finset.map_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : inner_product_of_Z_up p n (lift_to_q_module_via_pi true + vec_to_int true) (q_sequence t lam e om n) =
          t * inner_product_of_Z_up p n (fun i μ => inverse_matrix_is_positive t lam e om n i μ + recurrence_seq t lam e om n i μ) (q_sequence t lam e om n) := by
        have := linear_in_first (p := p) n tt (inverse_matrix_is_positive t lam e om n) (recurrence_seq t lam e om n) (q_sequence t lam e om n)
        rw [h_norm_sq_nonneg] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (vec_to_int true m + sc_t_pow_fn true m))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (pS t lam e om n m - q_sequence t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (recurrence_seq t lam e om n m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) +
            ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (measurable_bounded_integrals.t_pow_r_eq t)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := entropy_additivity_entropy_bilinear_form_identities (p := p) (f := tt • recurrence_seq t lam e om n m) (g := measurable_bounded_integrals.t_pow_r_eq t)
          (h := difference_term t lam e om n m) ((imag_lower_bound.1 m).const_smul tt) sc_t_pow_nnreal_measurable ((hpS.1 m).sub (q_in_set.1 m))
          ⟨tt * transfer_data_structure_weight_decomposition_proximity, fun μ => mul_le_mul_of_nonneg_left (hBc m μ) (by positivity)⟩ ⟨tt, t_pow_le_tt⟩
          ⟨positive_dot_set, fun μ => tsub_le_self.trans (d_pow_d_pos m μ)⟩
        rw [entropy_smul_entropy_bilinear_form_identities, h_norm_sq_nonneg] at this; exact this
      have g_inverse_lipschitz : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (sc_t_pow_fn true m))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (pS t lam e om n m - q_sequence t lam e om n m)) =
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (measurable_bounded_integrals.t_pow_r_eq t)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) := rfl
      have eventually_property_c_at_top : ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((pS t lam e om n m μ : ℝ) - q_sequence t lam e om n m μ) * μ ∂inverse_measure_on_Ico p =
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p toNNReal_2) :=
        Finset.sum_congr rfl fun m _ => (integral_difference_measure_identity hw (h_q_sequence_bound m)).symm
      have bounded_height_and_index_main_implication := measurable_bounded_integrals.sum_symmetry_swap (p := p) hw h
      have hR := summed_bilinear_form_bound (p := p) (n := n) (f := fun _ => measurable_bounded_integrals.t_pow_r_eq t) (g := difference_term t lam e om n)
        height_of_finite_family_nonneg.le zero_le_one (fun _ μ _ => sc_t_pow_le_t μ) hτ1
      have := h_sum_bound_4 _ hR
      rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top]
      unfold measurable_bounded_integrals.main_expression
      linarith
    · congr 1; funext v
      show mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (tt • inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (tt • recurrence_seq t lam e om n) L' =
        tt • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (inverse_matrix_is_positive t lam e om n) L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (recurrence_seq t lam e om n) L')
      rw [cone_construction_smul automorphic_data_structure_automorphic_equivariance_bounds haN tt (left_component_satisfies_property h_reg_cond), cone_construction_smul automorphic_data_structure_automorphic_equivariance_bounds imag_lower_bound tt (right_component_satisfies_property h_reg_cond), box_equivariant]
  · intro N hN hcard L L' hF
    have key := q1_nat_degree N hN (fun _ => false) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : inner_product_of_Z_up p n (lift_to_q_module_via_pi false + vec_to_int false) (q_sequence t lam e om n) =
          t * inner_product_of_Z_up p n (fun i μ => w_sequence t lam e om n i μ + sequence_x t lam e om n i μ) (q_sequence t lam e om n) := by
        have := linear_in_first (p := p) n tt (w_sequence t lam e om n) (sequence_x t lam e om n) (q_sequence t lam e om n)
        rw [h_norm_sq_nonneg] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (vec_to_int false m + sc_t_pow_fn false m))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (pS t lam e om n m - q_sequence t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (w_sequence t lam e om n m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show t * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (w_sequence t lam e om n m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) =
          inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (tt • w_sequence t lam e om n m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) by rw [entropy_smul_entropy_bilinear_form_identities, h_norm_sq_nonneg]]
        refine integral_product_invariance fun μ hμ => ?_
        show (tt * sequence_x t lam e om n m μ + m_mu_map m μ) * (pS t lam e om n m μ - q_sequence t lam e om n m μ) =
          (tt * w_sequence t lam e om n m μ) * (pS t lam e om n m μ - q_sequence t lam e om n m μ)
        by_cases hlt : q_sequence t lam e om n m μ < pS t lam e om n m μ
        · have hxy := (interlacing_bounds h m (hpos μ hμ)).2.1.1
          simp only [m_mu_map, hlt, ↓reduceIte]
          rw [← mul_add, add_tsub_cancel_of_le hxy]
        · rw [tsub_eq_zero_of_le (not_lt.1 hlt), mul_zero, mul_zero]
      have g_inverse_lipschitz : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (sc_t_pow_fn false m))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (pS t lam e om n m - q_sequence t lam e om n m)) =
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (m_mu_map m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) := rfl
      have eventually_property_c_at_top : ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((pS t lam e om n m μ : ℝ) - q_sequence t lam e om n m μ) * μ ∂inverse_measure_on_Ico p =
          ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (difference_term t lam e om n m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p toNNReal_2) :=
        Finset.sum_congr rfl fun m _ => (integral_difference_measure_identity hw (h_q_sequence_bound m)).symm
      have bounded_height_and_index_main_implication := measurable_bounded_integrals.k_times_t_identity (p := p) hw h
      have hR := summed_bilinear_form_bound (p := p) (n := n) (f := m_mu_map) (g := difference_term t lam e om n) height_of_finite_family_nonneg.le zero_le_one
        (fun m μ hμ => (h_rho_cond m μ hμ).trans (min_le_right _ _)) hτ1
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left (h_sum_bound_4 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.log_sum_expansion]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top]
      linarith
    · refine evaluation_agrees_on_set fun v boolean_component_weight => ?_
      have h_reg_cond := pair_preserves_property hE (hF v boolean_component_weight)
      simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
      show mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (tt • w_sequence t lam e om n) (L v) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (tt • sequence_x t lam e om n) (L' v) =
        tt • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (L v) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (sequence_x t lam e om n) (L' v))
      rw [cone_construction_smul automorphic_data_structure_automorphic_equivariance_bounds x_eq_phi_zero tt (left_component_satisfies_property h_reg_cond), cone_construction_smul automorphic_data_structure_automorphic_equivariance_bounds h_eval_nonzero_3 tt (right_component_satisfies_property h_reg_cond), box_equivariant]
  · intro N hN hcard L L' hF
    have key := h_total_degree_2 N hN (fun _ => ()) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : inner_product_of_Z_up p n (scaled_om_plus_one_truncated t om n + scaled_om t om) (base_error_term e om) =
          inner_product_of_Z_up p n (fun i μ => scaled_om_plus_one_truncated t om n i μ + scaled_om t om i μ) (base_error_term e om) := rfl
      have e2 : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (scaled_om t om m + measurable_bounded_integrals.t_pow_r_eq t))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (composition_measurable_bounded_integrals t lam e om m - base_error_term e om m)) =
          ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun μ => scaled_om t om i μ + measurable_bounded_integrals.t_pow_r_eq t μ))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun μ => composition_measurable_bounded_integrals t lam e om i μ - base_error_term e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have g_inverse_lipschitz : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (measurable_bounded_integrals.t_pow_r_eq t))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (composition_measurable_bounded_integrals t lam e om m - base_error_term e om m)) =
          ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (measurable_bounded_integrals.t_pow_r_eq t))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun μ => composition_measurable_bounded_integrals t lam e om i μ - base_error_term e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have eventually_property_c_at_top : ∑ m ∈ Finset.range n, ∫ μ in support_interval p, ((composition_measurable_bounded_integrals t lam e om m μ : ℝ) - base_error_term e om m μ) * μ ∂inverse_measure_on_Ico p =
          ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun μ => composition_measurable_bounded_integrals t lam e om i μ - base_error_term e om i μ))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p toNNReal_2) :=
        Finset.sum_congr rfl fun m _ => (integral_difference_measure_identity hw (hb_upper_bound_by_iterated_power m)).symm
      have bounded_height_and_index_main_implication := measurable_bounded_integrals.indicator_energy_bound (p := p) hw h
      have hR := summed_bilinear_form_bound (p := p) (n := n) (f := fun _ => measurable_bounded_integrals.t_pow_r_eq t)
        (g := fun i μ => composition_measurable_bounded_integrals t lam e om i μ - base_error_term e om i μ) height_of_finite_family_nonneg.le zero_le_one (fun _ μ _ => sc_t_pow_le_t μ) hb1
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left (h_sum_bound_4 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.log_sum_expansion]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top]
      linarith
    · refine evaluation_agrees_on_set fun v boolean_component_weight => ?_
      have h_reg_cond := pair_preserves_property hE (hF v boolean_component_weight)
      simp only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
      have hA : scaled_om_plus_one_truncated t om n = tt • om_plus_one_truncated om n := by
        funext i μ
        simp only [scaled_om_plus_one_truncated, om_plus_one_truncated, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [tt]
      show mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (scaled_om_plus_one_truncated t om n) (L v) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (scaled_om t om) (L' v) =
        tt • (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n (om_plus_one_truncated om n) (L v) ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n om (L' v))
      rw [hA, show scaled_om t om = tt • om from rfl, cone_construction_smul automorphic_data_structure_automorphic_equivariance_bounds h_w_le_m tt (left_component_satisfies_property h_reg_cond),
        cone_construction_smul automorphic_data_structure_automorphic_equivariance_bounds hom tt (right_component_satisfies_property h_reg_cond), box_equivariant]

end additive_combinatorics_sieve
