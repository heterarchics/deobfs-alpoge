module

public import Proofs.large_param_existence_2
public import Proofs.vanishing_norm_bounds_2
public import Proofs.diophantine_counting_estimate
public import Proofs.index_restriction_decomposition
public import Proofs.reduction_distance_bounds
public import Proofs.product_pairwise_distance
public import Proofs.prime_lift_element
public import Proofs.lifting_lower_bound
public import Proofs.flat_function_bounds
public import Proofs.inverse_bound_inequality
public import Proofs.galois_discrepancy_bound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem full_sieve_construction.lift_fiber_construction (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      inner_product_form (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (R.zmod_two X full_theorem_hypotheses_bundle) ≤ R.complexity_bound_independence_sieve_construction + tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ (-9 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨cN, hN⟩ := full_sieve_construction.vanishing_and_norm_bounds (L := L) β₀ A a K₀ Q cH
  obtain ⟨supported_by_K_only, hL⟩ := main_structure_spectral_character_approximation.main_counting_estimate_diophantine_approximation_main_10 (L := L) hH 4 1
  obtain ⟨hx_lower_bound, hB⟩ := lifting_expression_lower_bound.round_gamma_bounds (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cF cN) (max supported_by_K_only 8), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have hcF : cF ≤ threshold_n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have pow_le_house_pow : cN ≤ threshold_n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have supported_by_k_3 : supported_by_K_only ≤ threshold_n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_iterate_ge_two : 8 ≤ threshold_n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨j_invariant_formula_sigma_embedding_derivations, hxF⟩ := hF threshold_n hcF scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨h_log_cubed_2, h_alpha_coord_eq⟩ := hN threshold_n pow_le_house_pow scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max j_invariant_formula_sigma_embedding_derivations h_log_cubed_2) (max hx_lower_bound (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun tendsto_to_zero_transverse_tendsto R hx X full_theorem_hypotheses_bundle h_encard_le => ?_⟩
  have h_exists_f : j_invariant_formula_sigma_embedding_derivations ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have exists_not_le_2 : h_log_cubed_2 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have x_le_analytic_bound : hx_lower_bound ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have beta_t_bound : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ tendsto_to_zero_transverse_tendsto.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have h_upper_tail_2 : 100 ≤ tendsto_to_zero_transverse_tendsto.x := by nlinarith
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  obtain ⟨h_intro_23, h_intro_var_14, closure_under_ops, h_main_2, h_analytic_closure_6, h_analytic_closure_3, closure_prop, -, h_closure_exists, h_q_in_omega_set, card_bound_10, h_analytic_closure_5⟩ := hxF tendsto_to_zero_transverse_tendsto R h_exists_f
  obtain ⟨-, -, -, -, -, h_kernel_norm_sq⟩ := h_alpha_coord_eq tendsto_to_zero_transverse_tendsto R exists_not_le_2 X full_theorem_hypotheses_bundle h_encard_le
  have hX1 := hB scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B tendsto_to_zero_transverse_tendsto R x_le_analytic_bound
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds L ⟨R.q₀, R.q0_prime⟩ := by
    show ¬ ((R.q₀ : ℕ) : ℤ) ∣ NumberField.discr L
    intro hdvd
    have kernel_nonzero_2 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : R.q₀ ≤ (NumberField.discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr kernel_nonzero_2) this
    have h2 : ((NumberField.discr L).natAbs : ℤ) ≤ K₀ := by
      rw [Int.natCast_natAbs]; exact R.log_discriminant_height_bound_reduction_valuation_roth
    have h3 := R.k0_lt_q0
    omega
  obtain ⟨p₀, hp₀⟩ := prime_lift_existence.prime_lifts_to_element ⟨R.q₀, R.q0_prime⟩ cone_satisfaction
  have hP : (p₀.1.P : ℕ) = R.q₀ := by rw [hp₀]
  have hmem : p₀ ∈ R.supp := (R.mem_supp p₀).2 (Or.inl ⟨by rw [hP]; exact R.k0_lt_q0,
    by rw [hP]; exact Nat.le_self_pow two_ne_zero _⟩)
  set p : R.supp := ⟨p₀, hmem⟩ with min_fac_def
  have hPp : (p.1.1.P : ℕ) = R.q₀ := hP
  set E : main_structure_spectral_character_approximation L := R.L' p with hE
  have intro_hypothesis : E.valid_encoding_structure_conditional_midpoint_protocol threshold_n := R.valid_encoding_conditional p₀ hmem
  have h_conjugation : E.P = R.q₀ := hP
  set f : R.irreducible_complex_representation_data → main_structure_spectral_character_approximation.quotient_valid_sections L := fun k => E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) with h_def_f
  have analytic_sum_eq : ∀ (b : Fin tendsto_to_zero_transverse_tendsto.I) τ u, ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b},
      R.S k.1 (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2 := by
    intro b τ u
    have := h_intro_var_14 p b τ u
    simpa only [flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b] using this
  have analytic_closure_sum : ∀ (b : Fin tendsto_to_zero_transverse_tendsto.I) τ u, ∑ i ∈ Finset.range (E.alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b},
      R.S k.1 (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log E.P) ≤ tendsto_to_zero_transverse_tendsto.sc.n := by
    intro b τ u
    have := closure_under_ops p hPp b τ u
    simpa only [flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b] using this
  have q_minus_n_nonneg : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 := by positivity
  have h_deriv_ne : ∀ k τ j, f k τ j ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 :=
      flat_function_bounds.flat_bound_by_uniform_M (h_intro_23 p (R.index_to_component k)) q_minus_n_nonneg (analytic_sum_eq (R.index_to_component k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by linarith [show (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling from Nat.cast_nonneg _]
    exact_mod_cast h2
  have hdisj : ∀ k k', k ≠ k' → R.index_to_component k = R.index_to_component k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 :=
    fun k k' degree_le_x hb τ j h0 => flat_function_bounds.flat_support_separated (h_intro_23 p (R.index_to_component k))
      (k := ⟨k, rfl⟩) (k' := ⟨k', hb.symm⟩) (fun h => degree_le_x (congrArg Subtype.val h)) τ j h0
  have bound_second : ∀ b V, E.fiber_sum (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.index_to_component k₁ = b), f k₁ τ j) V ≤
      tendsto_to_zero_transverse_tendsto.sc.n := by
    intro b V
    have h := flat_function_bounds.flat_sum_bounded_by_M (h_intro_23 p b) (analytic_closure_sum b) V
    have he : (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.index_to_component k₁ = b), f k₁ τ j) =
        (fun τ j => ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1) τ j) := by
      funext τ j; exact flat_function_bounds.finsum_filter_eq_subtype R.index_to_component b (fun k => f k τ j)
    rw [he]; exact_mod_cast h
  have ha := R.a_nonneg
  have jac_det_field : (1 : ℝ) ≤ R.Z := by linarith [R.lower_bound_z]
  have h_q0_ge_one : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have x_pow_le_rz : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_q0_ge_one
    have h3 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.z_upper_bound]
  have h_is_integral_14 : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ x_pow_le_rz
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_x_le_shift : tendsto_to_zero_transverse_tendsto.x ^ (4 : ℕ) ≤ R.Z := (pow_le_pow_right₀ hx1 (by norm_num)).trans h_is_integral_14
  have iterate_height_growth : R.Z ≤ R.Z ^ 4 := le_self_pow₀ jac_det_field (by norm_num)
  have h_gamma_bound : (tendsto_to_zero_transverse_tendsto.I : ℝ) ≤ R.Z := by
    refine tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure.trans (le_trans ?_ x_pow_le_rz)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have lx_nonneg : 0 < Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_pos (by linarith)
  have rank_subset_le : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_map_poly_ge_one : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
    unfold sieve_data_spectral_character_approximation.log_sq_ceiling; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have term_awhyvo : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ R.Z := by
    have h1 : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) < tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 := by
      unfold sieve_data_spectral_character_approximation.log_sq_ceiling; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 2 := by gcongr
    have h3 : tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ 4 := by nlinarith
    linarith
  have h_r_ge_100 : (100 : ℝ) ≤ R.q₀ := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      conv_lhs => rw [← Real.rpow_one tendsto_to_zero_transverse_tendsto.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1
        (by have : (0 : ℝ) ≤ (a + 12) * cH := by positivity
            linarith)
    linarith [R.analytic_closure_bound]
  have hτ : R.sc'.τ ≤ 1 := additive_combinatorics_sieve.Field.field_galois_approximation.galois_discrepancy_bounds.tau_le_one R.sc'
  have hD1 : (1 : ℝ) ≤ Fintype.card tendsto_to_zero_transverse_tendsto.w.D := by rw [← additive_combinatorics_sieve.Field.field_galois_approximation.galois_discrepancy_bounds.galois_card_eq_D_card tendsto_to_zero_transverse_tendsto.w]; exact moller_column_decomposition
  have h_q_prime_pos : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
  have approximation_bound_4 : (R.q' : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := by
    have zero_character_bounded_denominator : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := Nat.cast_nonneg _
    have h1 : (R.q' : ℝ) ≤ Fintype.card tendsto_to_zero_transverse_tendsto.w.D * R.q' := le_mul_of_one_le_left h_q_prime_pos.le hD1
    have h2 : R.sc'.τ * tendsto_to_zero_transverse_tendsto.q ≤ 1 * tendsto_to_zero_transverse_tendsto.q := mul_le_mul_of_nonneg_right hτ zero_character_bounded_denominator
    linarith [h_q_in_omega_set]
  have h_is_integral_16 : (Fintype.card (Fin tendsto_to_zero_transverse_tendsto.I) : ℝ) ≤ E.Z ^ 4 := by rw [Fintype.card_fin]; exact h_gamma_bound.trans iterate_height_growth
  have next_witness : (Fintype.card R.irreducible_complex_representation_data : ℝ) ≤ E.Z ^ 4 := card_bound_10.trans iterate_height_growth
  have h_sum_bound_26 : E.entropy_bound_diophantine_approximation_main_10 R.irreducible_complex_representation_data tendsto_to_zero_transverse_tendsto.q ≤ E.Z ^ 4 := h_analytic_closure_5.trans iterate_height_growth
  have h_prod_not_in_d : E.entropy_bound_diophantine_approximation_main_10 (Fin tendsto_to_zero_transverse_tendsto.I) R.q' ≤ E.Z ^ 4 := by
    show (Fintype.card (Fin tendsto_to_zero_transverse_tendsto.I) : ℝ) * Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log R.q' ≤ R.Z ^ 4
    rw [Fintype.card_fin, ← additive_combinatorics_sieve.Field.field_galois_approximation.galois_discrepancy_bounds.galois_card_eq_D_card tendsto_to_zero_transverse_tendsto.w]
    have hl : Real.log R.q' ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := (Real.log_le_log h_q_prime_pos approximation_bound_4).trans tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
    have h_last_bound_3 : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne R.q'))
    have hdx : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by nlinarith
    have two_x_cubed_le_z : 2 * tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ R.Z := by nlinarith
    calc (tendsto_to_zero_transverse_tendsto.I : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * Real.log R.q' ≤ R.Z * tendsto_to_zero_transverse_tendsto.x * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) := by gcongr
      _ = R.Z * (2 * tendsto_to_zero_transverse_tendsto.x ^ 3) := by ring
      _ ≤ R.Z * R.Z := mul_le_mul_of_nonneg_left two_x_cubed_le_z (by linarith)
      _ ≤ R.Z ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ jac_det_field (by norm_num)
  have h_upsilon_sq_bound : tendsto_to_zero_transverse_tendsto.q * E.Υ ≤ E.top := by
    have h1 : (tendsto_to_zero_transverse_tendsto.q : ℝ) * E.Υ ≤ Real.exp (R.Z ^ 2) := (closure_prop p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) :=
      Real.exp_le_exp.2 ((pow_le_pow_right₀ jac_det_field (by norm_num)).trans (Nat.le_ceil _))
    have h3 : Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) ≤ (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by rw [h_conjugation]; linarith [Real.exp_one_lt_d9]) _
    have h4 : ((tendsto_to_zero_transverse_tendsto.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
      have ht : (E.top : ℝ) = (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
        show ((E.P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
        exact Nat.cast_pow _ _
      rw [ht]; push_cast; linarith
    exact_mod_cast h4
  have h_main_4 : E.parameter_constraints_diophantine_approximation_main_10 4 R.index_to_component tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q R.q' X full_theorem_hypotheses_bundle :=
    ⟨h_map_poly_ge_one, term_awhyvo, h_encard_le, h_is_integral_16, next_witness, h_sum_bound_26, h_prod_not_in_d, h_analytic_closure_6, h_analytic_closure_3, h_q_in_omega_set, h_upsilon_sq_bound, (closure_prop p).2.2.1⟩
  have h_domain : E.good_norm_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.sc.n R.q' := h_closure_exists p hPp
  have hnx : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := by
    have h1 : R.q₀ ^ tendsto_to_zero_transverse_tendsto.sc.n ≤ R.q' := by
      have := h_domain.2.1
      rw [h_conjugation] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) this
    have h_coeff_eq_5 : ((R.q₀ ^ tendsto_to_zero_transverse_tendsto.sc.n : ℕ) : ℝ) ≤ R.q' := by exact_mod_cast h1
    push_cast at h_coeff_eq_5
    have h2 : (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n ≤ tendsto_to_zero_transverse_tendsto.q := h_coeff_eq_5.trans approximation_bound_4
    have l_ne_one : 1 ≤ Real.log R.q₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 100)).trans h_r_ge_100)
    have h3 : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * Real.log R.q₀ ≤ Real.log tendsto_to_zero_transverse_tendsto.q := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith only [h_r_ge_100]) _) h2
    have h4 : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.n * Real.log R.q₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) l_ne_one
    linarith only [h3, h4, tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds]
  have h_squared_norm_mul : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ E.Z ^ 3 := by
    have h1 : 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ R.Z := by
      have h_d2_x_zero : (2 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := by nlinarith only [h_upper_tail_2]
      calc 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := mul_le_mul_of_nonneg_right h_d2_x_zero (sq_nonneg _)
        _ = tendsto_to_zero_transverse_tendsto.x ^ 4 := by ring
        _ ≤ R.Z := h_x_le_shift
    have h_last_result : R.Z ≤ R.Z ^ 3 := le_self_pow₀ jac_det_field (by norm_num)
    show (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ R.Z ^ 3
    linarith
  have hq' : R.q' = Q ^ R.r' * E.P ^ tendsto_to_zero_transverse_tendsto.sc.n := by
    show Q ^ R.r' * R.q₀ ^ tendsto_to_zero_transverse_tendsto.sc.n = Q ^ R.r' * E.P ^ tendsto_to_zero_transverse_tendsto.sc.n
    rw [h_conjugation]
  have hcop : (Q ^ R.r').Coprime E.P := by
    rw [h_conjugation]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes R.prime_q R.q0_prime).2
      (by have := R.q_le_k0; have := R.k0_lt_q0; omega))
  have h_morphism_eval_4 := hL E (intro_hypothesis.mono supported_by_k_3) R.index_to_component tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q R.q' X full_theorem_hypotheses_bundle h_main_4 f h_deriv_ne hdisj tendsto_to_zero_transverse_tendsto.sc.n (Q ^ R.r')
    bound_second h_squared_norm_mul h_domain hq' hcop
  have h_z_nonneg : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.nat_matrix_to_real := le_trans h_iterate_ge_two intro_hypothesis.1
  have hU : uniform_random_variable (fun o (k : R.irreducible_complex_representation_data) => X k o) :=
    independent_family_measure.indep_fst (E := fun o (k : R.irreducible_complex_representation_data) => X k o) (E' := fun o (b : Fin tendsto_to_zero_transverse_tendsto.I) => full_theorem_hypotheses_bundle b o) h_encard_le
  have h_upper_bound_7 : ∀ k, uniform_random_variable (X k) := fun k => (indep_pi_iff.mp hU).1 k
  have h_continuous_3 : ∀ k, chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling (E.mk_word (f k)) := fun k =>
    ⟨(h_main_2 k).1, (h_main_2 k).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, main_structure_spectral_character_approximation.approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => h_deriv_ne k τ j)⟩
  set h_eventual_log_bound : R.irreducible_complex_representation_data → tendsto_to_zero_transverse_tendsto.w.W.M.F := fun k => R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) tendsto_to_zero_transverse_tendsto.q (X k) with h_y_le_u_sq
  set point_y_coordinate : R.irreducible_complex_representation_data → tendsto_to_zero_transverse_tendsto.w.W.M.F := fun k => R.ℛ.sieve_map_definition (E.mk_word (f k)) tendsto_to_zero_transverse_tendsto.q (X k) with hyc
  have h_modular_form_eq : R.construct_height_function X = span_of_finset_pairwise Finset.univ h_eventual_log_bound := rfl
  have h_sq_le_mq_bound : dist (R.construct_height_function X) (span_of_finset_pairwise Finset.univ point_y_coordinate) ^ 2 = ∑ k, dist (h_eventual_log_bound k) (point_y_coordinate k) ^ 2 := by
    rw [h_modular_form_eq]
    exact sieve_data_structure_spectral_character_approximation.product_dist_squared_equals_sum_dist_squared (w := tendsto_to_zero_transverse_tendsto.w) hU h_eventual_log_bound point_y_coordinate
      (fun k => R.ℛ.apply_satisfies (X k) (h_main_2 k) h_analytic_closure_6 (h_upper_bound_7 k)) (fun k => R.ℛ.apply_satisfies (X k) (h_continuous_3 k) h_analytic_closure_6 (h_upper_bound_7 k))
      (fun k => R.ℛ.fix (X k) (h_main_2 k) h_analytic_closure_6 (h_upper_bound_7 k)) (fun k => R.ℛ.fix (X k) (h_continuous_3 k) h_analytic_closure_6 (h_upper_bound_7 k))
  have hk : ∀ k, dist (h_eventual_log_bound k) (point_y_coordinate k) ^ 2 ≤
      energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.dist_xi_zeta_bound (by omega) (by omega) (h_main_2 k) (h_continuous_3 k) h_analytic_closure_6 (h_upper_bound_7 k)
  have h_reindex : ∀ b : Fin tendsto_to_zero_transverse_tendsto.I, ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b},
      energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k.1)) (E.mk_word (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (main_structure_spectral_character_approximation.flat_weighted_sum_bound (h_intro_23 p b) tendsto_to_zero_transverse_tendsto.log_sq_ceiling) ?_
    exact mul_le_mul_of_nonneg_left (hX1 p hPp) (by positivity)
  have h_sum_eq_3 : ∑ k, energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)) ≤
      tendsto_to_zero_transverse_tendsto.I * (Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.index_to_component (fun k => energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)))]
    calc _ ≤ ∑ _b : Fin tendsto_to_zero_transverse_tendsto.I, (Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => h_reindex b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have analytic_approx : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.sc_T_lower_bound
  have valuation_subring_integral : 0 < R.sc'.T := by linarith
  have h_ramification_tower : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have cast_expansion_eq : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ jac_det_field h_iterate_ge_two) intro_hypothesis.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos valuation_subring_integral 8) cast_expansion_eq)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 valuation_subring_integral.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos h_z_nonneg 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos h_z_nonneg 2) (pow_le_pow_right₀ jac_det_field (by norm_num))
  have h_card_sc_bound : (Fintype.card R.irreducible_complex_representation_data : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.irreducible_complex_representation_data : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul card_bound_10 h_ramification_tower (mul_nonneg R.sc'.chain_edge_lengths_positive.le (sq_nonneg _)) h_z_nonneg.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_z_nonneg.ne', one_mul]
  have h_exp_lower_bound_2 : tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_sc_ratio_bound : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ 27)⁻¹ ≤ 2 * (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ := by
    have hx2 : tendsto_to_zero_transverse_tendsto.x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have linear_bound_sq : (0 : ℝ) ≤ (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le _)
    rw [show tendsto_to_zero_transverse_tendsto.x ^ 27 = tendsto_to_zero_transverse_tendsto.x ^ 25 * tendsto_to_zero_transverse_tendsto.x ^ 2 by ring, mul_inv, ← mul_assoc]
    calc (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ * (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹ ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 * (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ * (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnx linear_bound_sq) (inv_nonneg.2 (sq_nonneg _))
      _ = 2 * (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ * (tendsto_to_zero_transverse_tendsto.x ^ 2 * (tendsto_to_zero_transverse_tendsto.x ^ 2)⁻¹) := by ring
      _ = 2 * (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ := by rw [mul_inv_cancel₀ hx2, mul_one]
  have hS2 : dist (R.construct_height_function X) (span_of_finset_pairwise Finset.univ point_y_coordinate) ^ 2 ≤
      16 * tendsto_to_zero_transverse_tendsto.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ + R.Z⁻¹ := by
    rw [h_sq_le_mq_bound]
    have hs1 : ∑ k, dist (h_eventual_log_bound k) (point_y_coordinate k) ^ 2 ≤ ∑ k, energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)) +
        Fintype.card R.irreducible_complex_representation_data * (R.sc'.e * R.sc'.T ^ 2) := by
      calc _ ≤ ∑ k, (energy_form tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) (E.mk_word (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hI0 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := Nat.cast_nonneg _
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have log_bound_8 : (tendsto_to_zero_transverse_tendsto.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ))) ≤
        16 * tendsto_to_zero_transverse_tendsto.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹ := by
      rw [h_exp_lower_bound_2]
      have z_sub_x_ne_zero : (0 : ℝ) ≤ 8 * tendsto_to_zero_transverse_tendsto.I * Fintype.card (L ≃ₐ[ℚ] L) := by positivity
      calc (tendsto_to_zero_transverse_tendsto.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * tendsto_to_zero_transverse_tendsto.sc.n * (8 * (tendsto_to_zero_transverse_tendsto.x ^ 27)⁻¹)) =
            8 * tendsto_to_zero_transverse_tendsto.I * Fintype.card (L ≃ₐ[ℚ] L) * ((tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ 27)⁻¹) := by ring
        _ ≤ 8 * tendsto_to_zero_transverse_tendsto.I * Fintype.card (L ≃ₐ[ℚ] L) * (2 * (tendsto_to_zero_transverse_tendsto.x ^ 25)⁻¹) := mul_le_mul_of_nonneg_left h_sc_ratio_bound z_sub_x_ne_zero
        _ = _ := by ring
    linarith
  have inner_product_bound_5 : inner_product_form (span_of_finset_pairwise Finset.univ point_y_coordinate ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (R.zmod_two X full_theorem_hypotheses_bundle) ≤ R.complexity_bound_independence_sieve_construction + (R.Z ^ 1)⁻¹ := h_morphism_eval_4
  have hlip : inner_product_form (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (R.zmod_two X full_theorem_hypotheses_bundle) - inner_product_form (span_of_finset_pairwise Finset.univ point_y_coordinate ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (R.zmod_two X full_theorem_hypotheses_bundle) ≤
      norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) * dist (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (span_of_finset_pairwise Finset.univ point_y_coordinate ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) := by
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle), normed_smul_metric_space.inner_symm_normed_cone_structure (span_of_finset_pairwise Finset.univ point_y_coordinate ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)]
    exact normed_smul_metric_space.inner_lipschitz_in_second_arg _ _ _
  have hdb : dist (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (span_of_finset_pairwise Finset.univ point_y_coordinate ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ≤
      dist (R.construct_height_function X) (span_of_finset_pairwise Finset.univ point_y_coordinate) := by
    have h := normed_smul_metric_space.op_lipschitz (R.construct_height_function X) (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (span_of_finset_pairwise Finset.univ point_y_coordinate) (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
    rwa [dist_self, add_zero] at h
  have valuation_bound_submodule_2 : 0 ≤ norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) := dist_nonneg
  have hfin := inverse_bound_inequality.upper_bound_on_S beta_t_bound moller_column_decomposition (by exact_mod_cast R.I_pos) h_is_integral_14 h_kernel_norm_sq valuation_bound_submodule_2 dist_nonneg hS2
  have h_char_eval : (R.Z ^ 1)⁻¹ ≤ R.Z⁻¹ := by rw [pow_one]
  have h_sub_ne_zero : tendsto_to_zero_transverse_tendsto.x ^ (-9 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 9)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hmul := mul_le_mul_of_nonneg_left hdb valuation_bound_submodule_2
  rw [h_sub_ne_zero]
  linarith

end spectral_character_approximation
