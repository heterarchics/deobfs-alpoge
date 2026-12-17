module

public import Proofs.sieve_weighted_bounds
public import Proofs.explicit_formula_smooth_sum
public import Proofs.sieve_data_existence
public import Proofs.prime_interval_existence
public import Proofs.frobenius_automorphism
public import Proofs.ring_hom_split_primes
public import Proofs.bounded_approximants_density
public import Proofs.asymptotic_approximation
public import Proofs.independent_set_sieve
public import Proofs.smooth_number_existence
public import Proofs.polynomial_threshold_bound
public import Proofs.frobenius_density_monotone
public import Proofs.prime_discriminant_bound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


open independent_set_frobenius_density

open Classical in
theorem existence_of_constants_for_covering (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) (hR : main_independence_existence L) (hC : smooth_sum_bound_property (arith_frob_density L)) :
    ∃ K₀ Q cH : ℕ, ∀ (β₀ A a : ℝ), 0 < β₀ → β₀ ≤ 1 / 10 → 12 ≤ A → 0 ≤ a → ∀ threshold_n : ℕ,
    ∃ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B, x₀ ≤ tendsto_to_zero_transverse_tendsto.x → 1 ≤ tendsto_to_zero_transverse_tendsto.I → Nonempty (full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) := by
  obtain ⟨Q, hQp, h_pow_ineq_5, hq_exists⟩ := exists_large_prime_not_dividing_discriminant L
  obtain ⟨h_exponent, h_exponent_2⟩ := exists_exponent_for_field L hH 20
  obtain ⟨uniform_exponent, h_uniform_exponent, h_valuation_bound_15⟩ := exists_uniform_exponent hR
  obtain ⟨X₀, h_x_nonneg⟩ := prime_in_interval_existence hC
  refine ⟨max Q (NumberField.discr L).natAbs, Q, max h_exponent 1, ?_⟩
  intro β₀ A a hβ₀ h_weakly_holomorphic hA ha threshold_n
  have moller_column_decomposition : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  obtain ⟨c', sieve_param, chi_exists⟩ := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.exists_sieve_data_with_parameters hH (threshold_n + 8) (by omega)
  have height_product_bound : 5 * ((threshold_n + 2 : ℕ) : ℝ) * uniform_exponent + 1 ≤ ((5 * (threshold_n + 2) * ⌈uniform_exponent⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil uniform_exponent
    push_cast
    nlinarith
  obtain ⟨h_threshold_2, house_pow_le_pow_house⟩ := existence_of_threshold_with_polynomial_bounds a ha (max h_exponent 1) (Fintype.card (L ≃ₐ[ℚ] L)) (threshold_n + 2)
    (5 * (threshold_n + 2) * ⌈uniform_exponent⌉₊ + 1) c' (threshold_n + 8) threshold_n uniform_exponent h_uniform_exponent (by omega) (by omega) rfl sieve_param height_product_bound
  refine ⟨threshold_n + 2, 5 * (threshold_n + 2) * ⌈uniform_exponent⌉₊ + 1, max h_threshold_2 (max h_exponent 1), fun c hc B => ?_⟩
  obtain ⟨h_pow_bound_7, hxp⟩ := house_pow_le_pow_house c (le_of_max_le_left hc) B
  obtain ⟨x_extension, hxs⟩ := exists_large_smooth_number a ha (max h_exponent 1) (Fintype.card (L ≃ₐ[ℚ] L)) (max Q (NumberField.discr L).natAbs)
    moller_column_decomposition uniform_exponent B
  obtain ⟨bounded_approx_exists, hxg⟩ := existence_of_bounded_approximants_independent_set_frobenius_density a ha
  obtain ⟨approx_exists_2, hxt⟩ := asymptotic_approximation_existence a ha
  refine ⟨max (max (max h_pow_bound_7 x_extension) (max bounded_approx_exists approx_exists_2)) (max X₀ 100), fun tendsto_to_zero_transverse_tendsto hx hI => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨u_eval, hxs'⟩, x_in_basic_open, h_x_not_in_t⟩, h_shift_eq_x_div_k, beta_t_bound⟩ := hx
  have hS := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hcpos : 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have analytic_approx : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := by linarith [tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound]
  have norm_le_one_2 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (one_le_pow₀ analytic_approx) hS.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.h := by linarith
  have one_le_ht : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := by nlinarith
  have h_lo_le_one : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo := le_trans (one_le_pow₀ one_le_ht) hS.lower_endpoint_bound
  have h_lo_bounded : tendsto_to_zero_transverse_tendsto.sc.lo ≤ tendsto_to_zero_transverse_tendsto.sc.Y := by
    obtain ⟨P, hP⟩ : tendsto_to_zero_transverse_tendsto.sc.ω.S.Nonempty := by
      by_contra kernel_nonzero_2
      rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero_2
      have := tendsto_to_zero_transverse_tendsto.sc.ω.gaussian_sum_one_dim_bound
      rw [kernel_nonzero_2, Finset.sum_empty] at this
      exact zero_ne_one this
    exact le_trans (tendsto_to_zero_transverse_tendsto.sc.scaled_component_has P hP).1 (tendsto_to_zero_transverse_tendsto.sc.scaled_component_has P hP).2
  have implication_chain : (1 : ℝ) ≤ cost_expression_a_cH a (max h_exponent 1) := by
    unfold cost_expression_a_cH
    have : (0 : ℝ) ≤ ((max h_exponent 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h_max_bound_4 : X₀ ≤ tendsto_to_zero_transverse_tendsto.x ^ cost_expression_a_cH a (max h_exponent 1) := by
    refine le_trans h_shift_eq_x_div_k ?_
    calc tendsto_to_zero_transverse_tendsto.x = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ cost_expression_a_cH a (max h_exponent 1) := Real.rpow_le_rpow_of_exponent_le hx1 implication_chain
  obtain ⟨q₀, h_q0, term_vmfwha, indep_on_z, h_exists_8⟩ := h_x_nonneg _ h_max_bound_4
  obtain ⟨h_le_to_nat, z_lower_bound_2, h_is_integral_14, h_support_le_z, h_fifth_component_2, map_eq_target, obtain_rest, obtain_hypothesis, hxq, h_last_21, h_decomposition_2, term_taheue, h_approx_bound_10, h_eq_q⟩ :=
    hxs tendsto_to_zero_transverse_tendsto.x hxs' tendsto_to_zero_transverse_tendsto.sc.lo tendsto_to_zero_transverse_tendsto.sc.Y tendsto_to_zero_transverse_tendsto.w.supported_by_K_only tendsto_to_zero_transverse_tendsto.q q₀ h_lo_le_one h_lo_bounded hS.log_y_bound_4 hS.bound_le_S tendsto_to_zero_transverse_tendsto.x_sq_log_bound (Nat.cast_pos.2 (Nat.pos_of_ne_zero tendsto_to_zero_transverse_tendsto.q_ne_zero_2.out)) indep_on_z h_exists_8
  have h_power_product_bound_2 : 10 * uniform_exponent * max tendsto_to_zero_transverse_tendsto.w.supported_by_K_only 1 ≤ power_product_q0_x_a_d (Fintype.card (L ≃ₐ[ℚ] L)) q₀ tendsto_to_zero_transverse_tendsto.x a := by
    rwa [abs_of_pos (by linarith : (0 : ℝ) < uniform_exponent)] at obtain_rest
  set Z := power_product_q0_x_a_d (Fintype.card (L ≃ₐ[ℚ] L)) q₀ tendsto_to_zero_transverse_tendsto.x a with z_def_4
  obtain ⟨h_decomposition_7, h_t_le_sq, h_main_claim, h_r_a_bound, h_inv_sq_le_b_sq, h_inv_map_cast, tower_relation, log_height_bound_9, hB1, h_t_le_b, h_encard_bound, wronskian_derivation_2, h_extra_data, theta_series_linear, hγ, hβ₁⟩ :=
    hxp tendsto_to_zero_transverse_tendsto.x tendsto_to_zero_transverse_tendsto.sc.T tendsto_to_zero_transverse_tendsto.h tendsto_to_zero_transverse_tendsto.sc.lo tendsto_to_zero_transverse_tendsto.sc.Y tendsto_to_zero_transverse_tendsto.sc.ω.Λ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only Z u_eval hS.sc_T_lower_bound hS.t_pow_le_h hS.lower_endpoint_bound hS.scale_bound h_lo_bounded
      hS.log_y_bound_4 h_is_integral_14 h_le_to_nat h_power_product_bound_2
  have jac_det_field : (1 : ℝ) ≤ Z := by linarith
  have h_power_bound_23 : Z ≤ Z ^ (threshold_n + 2) := le_self_pow₀ jac_det_field (by omega)
  have h_z_power_bound : (100 : ℝ) ≤ Z ^ (threshold_n + 2) := le_trans z_lower_bound_2 h_power_bound_23
  have h_power_le_2 : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 ≤ Z ^ (threshold_n + 2) := le_trans h_support_le_z h_power_bound_23
  have hn1 : 1 ≤ ⌈Z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c'', sc', h_constant_bound_2, h_omega_ge_half, h_log_ratio, hY', hn', hT', coroot_commutes_with_other_e, hτ', hG', ⟨ℛ⟩⟩ :=
    chi_exists tendsto_to_zero_transverse_tendsto.w tendsto_to_zero_transverse_tendsto.sc (Z ^ (threshold_n + 2)) ⌈Z⌉₊ (tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x * Z ^ (threshold_n + 2))
      (additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono (w := tendsto_to_zero_transverse_tendsto.w) tower_relation hS.field_sieve_condition) hS.Y_sandwich_bound hS.lo_is_nat_floor h_z_power_bound h_power_le_2 h_main_claim hn1 log_height_bound_9
      hB1 h_t_le_b h_encard_bound
  have h_pow_pos_9 : (0 : ℝ) < Z ^ (threshold_n + 2) := lt_of_lt_of_le one_pos (le_trans jac_det_field h_power_bound_23)
  have h_z_nonneg : (0 : ℝ) < Z := lt_of_lt_of_le one_pos jac_det_field
  have he'' : sc'.e = (sc'.T ^ (threshold_n + 8))⁻¹ := by rw [coroot_commutes_with_other_e, hT']
  have h_eta_pos : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have h_ceil_bound_2 : tendsto_to_zero_transverse_tendsto.x ^ 6 ≤ ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h_pow_six_le_pow_seven : ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 7 := by
    have h1 : ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ) < tendsto_to_zero_transverse_tendsto.x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 6 := one_le_pow₀ hx1
    have h2 : tendsto_to_zero_transverse_tendsto.x ^ 6 + 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ 7 := by
      rw [pow_succ]
      have h7 : tendsto_to_zero_transverse_tendsto.x ^ 6 * 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 6 * tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have h_pos_nat_cast : (0 : ℝ) < ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) h_ceil_bound_2
  have ceil_pow_pos : 0 < ⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ := by exact_mod_cast h_pos_nat_cast
  have pow_le_pow_5 : tendsto_to_zero_transverse_tendsto.x ^ (-6 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have key_lemma_result : tendsto_to_zero_transverse_tendsto.x ^ (-7 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 7)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_eta_x_bound : tendsto_to_zero_transverse_tendsto.η * tendsto_to_zero_transverse_tendsto.x ^ (-7 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.η / ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ) := by
    rw [key_lemma_result, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h_eta_pos.le h_pos_nat_cast h_pow_six_le_pow_seven
  have h_ratio_bound_15 : tendsto_to_zero_transverse_tendsto.η / ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.η * tendsto_to_zero_transverse_tendsto.x ^ (-6 : ℝ) := by
    rw [pow_le_pow_5, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h_eta_pos.le (by positivity) h_ceil_bound_2
  have h_eta_pos_2 : 0 < tendsto_to_zero_transverse_tendsto.η / ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ) := div_pos h_eta_pos h_pos_nat_cast
  have h_eta_ratio_bound : tendsto_to_zero_transverse_tendsto.η / ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ) ≤ 1 / 50 :=
    le_trans (div_le_self h_eta_pos.le (by exact_mod_cast ceil_pow_pos)) tendsto_to_zero_transverse_tendsto.eta_bound_7
  have hK₁ : ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ * tendsto_to_zero_transverse_tendsto.K : ℕ) : ℝ) * (tendsto_to_zero_transverse_tendsto.η / ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ)) = Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [← tendsto_to_zero_transverse_tendsto.frame_K_transformation]; push_cast; field_simp
  obtain ⟨analytic_closure_result, h_chain_bound, h_closure_5, term_teudjz⟩ := hxt tendsto_to_zero_transverse_tendsto.x h_x_not_in_t tendsto_to_zero_transverse_tendsto.η (tendsto_to_zero_transverse_tendsto.η / ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ)) tendsto_to_zero_transverse_tendsto.h Z q₀
    (⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ * tendsto_to_zero_transverse_tendsto.K) height_bound_with_discriminant_height_and_lattice_definitions h_eta_pos_2 h_eta_ratio_bound tendsto_to_zero_transverse_tendsto.eta_lower_bound_2 h_eta_x_bound hK₁ hxq h_last_21
  have h_q0_ge_one : (1 : ℝ) ≤ q₀ := le_trans hx1 hxq
  have x1_div_a_le_s : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_cube_le_z : (q₀ : ℝ) ^ 3 ≤ Z := by
    have h3 : (q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 10 := pow_le_pow_right₀ h_q0_ge_one (by norm_num)
    have eval_sum_result : (q₀ : ℝ) ^ 10 ≤ (q₀ : ℝ) ^ 10 * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
      le_mul_of_one_le_right (by positivity) x1_div_a_le_s
    linarith
  have h_q_sq_le_z : (q₀ : ℝ) ^ 2 ≤ Z := le_trans (pow_le_pow_right₀ h_q0_ge_one (by norm_num)) h_cube_le_z
  have h_hx_ne_zero : 0 ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := by positivity
  have sieve_card_bound : ∀ g : Parameters, (g.K : ℝ) ≤ Z → Real.exp (g.K * g.η) ≤ Z → tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (Real.exp 1 * Z) ≤ g.β →
      g.β ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x → tendsto_to_zero_transverse_tendsto.w.full_approximation_property_field_sieve_construction (threshold_n + 8) sc' g := by
    intro g hK hE hb1 hb2
    obtain ⟨h_first_2, h_beta_decomp, term_rcuemq, h_beta_lattice, -, -⟩ := hβ₁ g.β hb1 hb2
    have volume_real_thin_eq := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono (w := tendsto_to_zero_transverse_tendsto.w) h_inv_map_cast hS.field_sieve_condition
    have hw : integral_section_main (threshold_n + 8) sc' g sc'.T := by
      unfold additive_combinatorics_sieve.integral_section_main
      rw [hT', h_log_ratio, hY', h_omega_ge_half]
      exact ⟨le_trans hK h_power_bound_23, le_trans hE h_power_bound_23, h_beta_decomp, term_rcuemq, h_beta_lattice, hS.lo_is_nat_floor, volume_real_thin_eq.existence_of_cover_bound, hS.Y_sandwich_bound⟩
    refine ⟨⟨⟨le_of_eq he'', ?_⟩, hw⟩, hw, ?_, ?_⟩
    · rw [hτ']
      exact inv_anti₀ (pow_pos h_pow_pos_9 _) (le_trans (pow_le_pow_right₀ (le_trans jac_det_field h_power_bound_23) h_constant_bound_2) h_first_2)
    · rw [hT', h_omega_ge_half, h_log_ratio]; exact volume_real_thin_eq
    · rw [hT']; exact h_power_le_2
  obtain ⟨cp, hcp⟩ := h_valuation_bound_15 tendsto_to_zero_transverse_tendsto.w.tomasking_structure tendsto_to_zero_transverse_tendsto.w.supported_by_K_only tendsto_to_zero_transverse_tendsto.w.m0 tendsto_to_zero_transverse_tendsto.w.entropy_admissible
  obtain ⟨s, hs, hscard⟩ := bounded_primes_finset_card (L := L) (q₀ ^ 2)
  have h_rat_in_o : Q ≤ max Q (NumberField.discr L).natAbs := le_max_left _ _
  have h_discr_lt_q : max Q (NumberField.discr L).natAbs < q₀ := by exact_mod_cast obtain_hypothesis
  have q_le_q_sq : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hmem : ∀ p : place_type_measure_minkowski_constructions L, p ∈ s.filter (fun p : place_type_measure_minkowski_constructions L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨
      (p.1.P : ℕ) = Q) ↔ (max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨
      (p.1.P : ℕ) = Q := by
    intro p
    rw [Finset.mem_filter, hs]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h2
    · rintro (⟨h1, h2⟩ | h2)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨by omega, Or.inr h2⟩
  set supp := s.filter (fun p : place_type_measure_minkowski_constructions L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨ (p.1.P : ℕ) = Q)
    with hsupp
  have iterate_lower_bound_2 : ∀ p ∈ supp, 5 ≤ (p.1.P : ℕ) := by
    intro p hp
    rcases (hmem p).1 hp with ⟨h1, -⟩ | h2 <;> omega
  have hleq : ∀ p ∈ supp, (p.1.P : ℕ) ≤ q₀ ^ 2 := fun p hp => (hs p).1 (Finset.mem_filter.1 hp).1
  have product_at_index_definition := fun (p : place_type_measure_minkowski_constructions L) (hp : p ∈ supp) =>
    hxg tendsto_to_zero_transverse_tendsto.x x_in_basic_open tendsto_to_zero_transverse_tendsto.h Z q₀ (p.1.P : ℕ) height_bound_with_discriminant_height_and_lattice_definitions (iterate_lower_bound_2 p hp) (hleq p hp) hxq h_last_21
  have h_prime_factor : 0 < h_x_cubed_q0 tendsto_to_zero_transverse_tendsto.h tendsto_to_zero_transverse_tendsto.x q₀ := by unfold h_x_cubed_q0; positivity
  have h_ratio_le_2 : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (Real.exp 1 * Z) ≤ h_x_cubed_q0 tendsto_to_zero_transverse_tendsto.h tendsto_to_zero_transverse_tendsto.x q₀ := by
    unfold h_x_cubed_q0
    refine div_le_div_of_nonneg_left h_hx_ne_zero (by positivity) ?_
    have : Z ≤ Real.exp 1 * Z := le_mul_of_one_le_left h_z_nonneg.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have orbit_representative_bound : h_x_cubed_q0 tendsto_to_zero_transverse_tendsto.h tendsto_to_zero_transverse_tendsto.x q₀ ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := by
    unfold h_x_cubed_q0
    exact div_le_self h_hx_ne_zero (one_le_pow₀ h_q0_ge_one)
  have h_lower_bound_45 : ((threshold_n + 8 : ℕ) : ℝ) ≤ sc'.T := by
    rw [hT']; exact le_trans (by exact_mod_cast sieve_param) h_extra_data
  have exp_le_bound : ∀ y : ℝ, y ≤ Z → y ≤ Real.exp (sc'.T ^ 5) := by
    intro y hy
    have h1 : Z ≤ sc'.T ^ 5 := by
      rw [hT']
      exact le_trans h_power_bound_23 (le_self_pow₀ (le_trans jac_det_field h_power_bound_23) (by norm_num))
    linarith [Real.add_one_le_exp (sc'.T ^ 5)]
  have h_supported_bound_4 : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ Real.exp (sc'.T ^ 5) := by
    refine exp_le_bound _ (le_trans (le_max_left _ 1) (le_trans ?_ h_power_product_bound_2))
    have : (1 : ℝ) ≤ 10 * uniform_exponent := by linarith
    have h0 : (0 : ℝ) ≤ max tendsto_to_zero_transverse_tendsto.w.supported_by_K_only 1 := le_trans zero_le_one (le_max_right _ _)
    exact le_mul_of_one_le_left h0 this
  have g_le_exp_t_pow5 : sc'.G ≤ Real.exp (sc'.T ^ 5) := by
    rw [hG', hT']
    have hc : (Z ^ (threshold_n + 2)) ^ c'' ≤ (Z ^ (threshold_n + 2)) ^ c' := pow_le_pow_right₀ (le_trans jac_det_field h_power_bound_23) h_constant_bound_2
    calc tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x * Z ^ (threshold_n + 2) * (Z ^ (threshold_n + 2)) ^ c''
        ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x * Z ^ (threshold_n + 2) * (Z ^ (threshold_n + 2)) ^ c' :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg h_hx_ne_zero h_pow_pos_9.le)
      _ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x * (Z ^ (threshold_n + 2)) ^ (c' + 1) := by ring
      _ ≤ _ := wronskian_derivation_2
  let G : ∀ p : place_type_measure_minkowski_constructions L, p ∈ supp → Parameters := fun p hp =>
    construct_parameters_from_bounds tendsto_to_zero_transverse_tendsto.x a tendsto_to_zero_transverse_tendsto.h q₀ (p.1.P : ℕ) h_prime_factor (product_at_index_definition p hp).1 (product_at_index_definition p hp).2.1
  have h_approximation_12 : ∀ p (hp : p ∈ supp), tendsto_to_zero_transverse_tendsto.w.full_approximation_property_field_sieve_construction (threshold_n + 8) sc' (G p hp) := fun p hp =>
    sieve_card_bound _ (product_at_index_definition p hp).2.2.2.2.2.2.2.1 (product_at_index_definition p hp).2.2.2.2.2.2.2.2.1 h_ratio_le_2 orbit_representative_bound
  have h_beta_bound_4 : ∀ g : Parameters, g.β ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x → g.β * sc'.T ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x * Z ^ (threshold_n + 2) := by
    intro g hg
    rw [hT']
    exact mul_le_mul_of_nonneg_right hg h_pow_pos_9.le
  have dense_embedding_exists : ∀ p : place_type_measure_minkowski_constructions L, ∃ S : dense_embedding_data tendsto_to_zero_transverse_tendsto.w.tomasking_structure cp p, ∀ hp : p ∈ supp,
      S.len ≤ Real.exp ((sc'.T ^ 5) ^ uniform_exponent * uniform_exponent) ∧
      Indep S (pair_set_spectral_character_approximation ℛ (G p hp)) ((G p hp).β * Z).toNNReal sc'.T
        (uniform_exponent * max tendsto_to_zero_transverse_tendsto.w.supported_by_K_only 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))) := by
    intro p
    by_cases hp : p ∈ supp
    · obtain ⟨hA1, h_le_sup_left⟩ := (hβ₁ _ h_ratio_le_2 orbit_representative_bound).2.2.2.2
      obtain ⟨S, h1, h2⟩ := independent_set_from_sieve ℛ h_uniform_exponent hcp p (G p hp) Z (by omega) h_lower_bound_45 he''
        (by rw [h_log_ratio, hY']; exact h_lo_bounded) (h_approximation_12 p hp) (h_beta_bound_4 _ orbit_representative_bound) hA1 (by rw [hT']; exact h_le_sup_left) g_le_exp_t_pow5 h_supported_bound_4
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(independent_set_nonempty_independent_set_frobenius_density hcp p).some, fun h => absurd h hp⟩
  have h_q0_2 : (0 : ℝ) < q₀ := by linarith
  have hu : (0 : ℝ) < (q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := mul_pos (pow_pos h_q0_2 _) (pow_pos (by linarith) _)
  have h_exists_u_2 : (q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 ≤ tendsto_to_zero_transverse_tendsto.q := by rw [hS.n_eq]; exact h_eq_q
  obtain ⟨r', h_scaling_bound, h_val_subring⟩ := exists_power_interval_containing_q (by omega : 2 ≤ Q) hu h_exists_u_2
  have hℓ : 0 ≤ Real.exp ((sc'.T ^ 5) ^ uniform_exponent * uniform_exponent) := (Real.exp_pos _).le
  have hcard : (supp.card : ℝ) ≤ Z := by
    have h1 : (supp.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (Module.finrank ℚ L : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have h3 := hscard
    rw [h2] at h3
    push_cast at h3
    linarith
  have squared_norm_bound_4 : average_gap (fun p => Classical.choose (dense_embedding_exists p)) supp ≤
      Real.exp (Z ^ (5 * (threshold_n + 2) * ⌈uniform_exponent⌉₊ + 1)) := by
    have h1 := sum_bound_by_log_times_length (fun p => Classical.choose (dense_embedding_exists p)) supp hℓ (M := (q₀ : ℝ) ^ 2)
      (fun p hp => by exact_mod_cast hleq p hp) (fun p hp => ((Classical.choose_spec (dense_embedding_exists p)) hp).1)
    refine le_trans h1 (le_trans ?_ theta_series_linear)
    have h_last_bound_3 : 0 ≤ Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ uniform_exponent * uniform_exponent) :=
      mul_nonneg (Real.log_nonneg (one_le_pow₀ h_q0_ge_one)) hℓ
    calc (supp.card : ℝ) * (Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ uniform_exponent * uniform_exponent))
        ≤ Z * (Z * Real.exp ((sc'.T ^ 5) ^ uniform_exponent * uniform_exponent)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right h_approx_bound_10 hℓ) h_last_bound_3 h_z_nonneg.le
      _ = Z ^ 2 * Real.exp (((Z ^ (threshold_n + 2)) ^ 5) ^ uniform_exponent * uniform_exponent) := by rw [hT']; ring
  refine ⟨{
    I_pos := hI
    bound_A_jR_ge_R := hA
    a_nonneg := ha
    h_beta_pos_2 := hβ₀
    h_beta_bound := h_weakly_holomorphic
    q_le_k0 := h_rat_in_o
    log_discriminant_height_bound_reduction_valuation_roth := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
    q_not_div_discr := hq_exists
    exists_good_approximation := monotone_upper_independent_set_frobenius_density (h_exponent_2 tendsto_to_zero_transverse_tendsto.w) (le_max_left _ _)
    c_h_lower_bound := le_max_right _ _
    ch_le_c := le_trans (le_max_right _ _) hc
    power_bound_16 := h_r_a_bound
    prime_q := hQp
    q_lower_bound_2 := h_pow_ineq_5
    M₀ := ⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊
    h_m0_pos := ceil_pow_pos
    h_eta_bound_5 := h_eta_x_bound
    eta_bound_2 := h_ratio_bound_15
    q₀ := q₀
    q0_prime := h_q0
    frob_density_one := term_vmfwha
    analytic_closure_bound := indep_on_z
    q_le_two_x := h_exists_8
    Z := Z
    z_upper_bound := le_of_eq rfl
    Z_O_i_le_S := h_le_to_nat
    lower_bound_z := z_lower_bound_2
    sc' := sc'
    B' := tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x * Z ^ (threshold_n + 2)
    nat_matrix_to_real := threshold_n + 8
    ℛ := ℛ
    t_eq_z_pow := hT'
    n'_eq := hn'
    omega_eq_2 := h_omega_ge_half
    h_lo_eq := h_log_ratio
    Y'_eq := hY'
    bound_le_S := h_support_le_z
    z_le_sc_n := by rw [hn']; exact Nat.le_ceil _
    log_bound_sqrt := by rw [h_log_ratio]; exact h_fifth_component_2
    h_log_bound_2 := by rw [hY']; exact map_eq_target
    k0_lt_q0 := h_discr_lt_q
    sieve_height_bound := h_decomposition_7
    product_xy_le_T := by rw [hT']; exact h_t_le_sq
    nat_matrix_to_real_2 := by omega
    e'_eq := he''
    linear_log_cubic_bound := by
      calc tendsto_to_zero_transverse_tendsto.sc.e ≤ (tendsto_to_zero_transverse_tendsto.sc.T ^ c)⁻¹ := hS.linear_log_cubic_bound
        _ ≤ ((Z ^ (threshold_n + 2)) ^ (threshold_n + 8 + 2))⁻¹ := h_inv_sq_le_b_sq
        _ = sc'.e / sc'.T ^ 2 := by rw [coroot_commutes_with_other_e, hT', pow_add, mul_inv, div_eq_mul_inv]
    params_x := construct_parameters_exp_decay tendsto_to_zero_transverse_tendsto.x (tendsto_to_zero_transverse_tendsto.η / ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ)) tendsto_to_zero_transverse_tendsto.h q₀ (⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ * tendsto_to_zero_transverse_tendsto.K) height_bound_with_discriminant_height_and_lattice_definitions h_eta_pos_2 h_eta_ratio_bound
    sieve_dim := ceil_log_q0sq_over_x_eta tendsto_to_zero_transverse_tendsto.x (tendsto_to_zero_transverse_tendsto.η / ((⌈tendsto_to_zero_transverse_tendsto.x ^ 6⌉₊ : ℕ) : ℝ)) q₀
    eta_def_2 := rfl
    beta_eq_exp_expr := rfl
    beta_bound_2 := analytic_closure_result
    beta_upper_bound := h_chain_bound
    full_approx_field_sieve := by
      refine sieve_card_bound _ h_closure_5 term_teudjz (le_trans ?_ analytic_closure_result) (le_trans h_chain_bound (div_le_self h_hx_ne_zero (one_le_pow₀ h_q0_ge_one)))
      refine div_le_div_of_nonneg_left h_hx_ne_zero (by positivity) ?_
      exact mul_le_mul_of_nonneg_left h_q_sq_le_z (Real.exp_pos 1).le
    beta_times_t_le_b := h_beta_bound_4 _ (le_trans h_chain_bound (div_le_self h_hx_ne_zero (one_le_pow₀ h_q0_ge_one)))
    sieve_k_eq := rfl
    cp := cp
    dense_embedding := fun p => Classical.choose (dense_embedding_exists p)
    supp := supp
    mem_supp := hmem
    β := h_x_cubed_q0 tendsto_to_zero_transverse_tendsto.h tendsto_to_zero_transverse_tendsto.x q₀
    β_eq := rfl
    γ := uniform_exponent * max tendsto_to_zero_transverse_tendsto.w.supported_by_K_only 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
    pl := fun p hp => {
      lower_bound_on_M := iterate_lower_bound_2 p hp
      pow_le := by
        rw [discriminator_card_equals_galois tendsto_to_zero_transverse_tendsto.w.tomasking_structure]
        refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) h_decomposition_2
        exact_mod_cast hleq p hp
      dual_pair_condition_orthogonal_partial_sums_bilinear_forms := Classical.choose (exists_automorphism_frobenius_power p)
      frob := Classical.choose_spec (exists_automorphism_frobenius_power p)
      g := G p hp
      beta_T_bounds := h_approximation_12 p hp
      beta_times_t_le_b_2 := h_beta_bound_4 _ orbit_representative_bound
      lower_monotone_in_level := (product_at_index_definition p hp).2.2.2.2.2.2.2.1
      exp_neg_keta_le_three_pow := (product_at_index_definition p hp).2.2.2.2.2.2.2.2.1
      N₁ := ceil_x_pow_2a30 tendsto_to_zero_transverse_tendsto.x a
      m₁ := ceil_log_P_x_a tendsto_to_zero_transverse_tendsto.x a (p.1.P : ℕ)
      alg_closure_zmod_p_unitary_approximation_setup := ceil_sum_log_ratio tendsto_to_zero_transverse_tendsto.x a q₀ (p.1.P : ℕ)
      h_n1_lower_bound := (product_at_index_definition p hp).2.2.1
      m_one_ge_one := (product_at_index_definition p hp).2.2.2.1
      m1_le_closure := (product_at_index_definition p hp).2.2.2.2.1
      eta_lower_bound := (product_at_index_definition p hp).2.2.2.2.2.1
      eta_decay_rate := (product_at_index_definition p hp).2.2.2.2.2.2.1
      frame_K_transformation := rfl
      υ := ceil_log_lo_sq_over_P tendsto_to_zero_transverse_tendsto.sc.lo (p.1.P : ℕ)
      sc_lo_sq_bound := by rw [h_log_ratio]; exact (power_bound_between_lo_squared_and_p_lo_squared h_lo_le_one (by have := iterate_lower_bound_2 p hp; omega)).1
      h_pow_le_mul_lo_sq := by rw [h_log_ratio]; exact (power_bound_between_lo_squared_and_p_lo_squared h_lo_le_one (by have := iterate_lower_bound_2 p hp; omega)).2
      γ := uniform_exponent * max tendsto_to_zero_transverse_tendsto.w.supported_by_K_only 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
      gamma_pos_x := by
        have h1 : (0 : ℝ) < max tendsto_to_zero_transverse_tendsto.w.supported_by_K_only 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h2 : (0 : ℝ) < sc'.T := by rw [hT']; exact h_pow_pos_9
        have h3 : (0 : ℝ) < sc'.e := by rw [he'']; positivity
        have h4 : (0 : ℝ) < uniform_exponent := by linarith
        positivity
      indep := ((Classical.choose_spec (dense_embedding_exists p)) hp).2 }
    beta_preserved := fun _ _ => rfl
    pl_gamma_eq := fun _ _ => rfl
    n_one_eq := fun _ _ => rfl
    m_one_def := fun _ _ => rfl
    closure_under_ops_bound := fun p hp => (product_at_index_definition p hp).2.2.2.2.2.2.2.2.2.1
    exp_bound_x := fun p hp => (product_at_index_definition p hp).2.2.2.2.2.2.2.2.2.2
    valid_encoding_conditional := fun p hp => ⟨by show threshold_n ≤ threshold_n + 8; omega,
      by show Z ^ threshold_n ≤ sc'.T; rw [hT']; exact pow_le_pow_right₀ jac_det_field (by omega),
      by
        show uniform_exponent * max tendsto_to_zero_transverse_tendsto.w.supported_by_K_only 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2)) ≤ (sc'.T ^ threshold_n)⁻¹
        rw [coroot_commutes_with_other_e, hT']; exact hγ⟩
    combined_norm_upper_bound := squared_norm_bound_4
    r' := r'
    q_bound := by rw [mul_assoc]; exact h_scaling_bound
    h_q_bound := by rw [mul_assoc]; exact h_val_subring }⟩

end spectral_character_approximation
