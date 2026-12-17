module

public import Proofs.automorphism_energy
public import Proofs.galois_field_decomposition
public import Proofs.galois_sieve_construction_2
public import Proofs.rational_approximation_base

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open spectral_character_approximation.sieve_data_structure_spectral_character_approximation.galois_sieve_construction_2 in
theorem multi_index_weighted_sum_bound {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c cH c'' c' : ℕ} {B : ℝ}
    (h_card_mul_le : galois_sieve_existence_property L (c + 10) cH) (S : mirror_pair_structure w sc c cH c'' c' B) {ν : Type} [Fintype ν] [DecidableEq ν]
    (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q w.D (q i)) (κ : ν → ℝ≥0)
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ht : ∀ i, chain_and_tails_property w sc c B m (a i)) (hq : ∀ i, is_admissible_packing w sc m (q i))
    (hX : ∀ i, uniform_random_variable (X i)) (hκ : ∀ i, κ i ≤ 1) :
    w.good_reduction_element (sieve_parameter_context.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.twisted_module_map 1 (X i))
      (span_of_finset_pairwise Finset.univ fun i => κ i • galois_sieve_construction_2.sieve_map_definition h_card_mul_le S (a i) (q i) (X i)) := by
  classical
  have hT := S.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨moller_column_decomposition, hdc, h_case⟩ := S.card_D_le_S
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := by linarith
  have cone_satisfaction : ∀ i, good_function_structure_probabilistic_independence_bounds w sc c B (a i) (q i) := fun i => sieve_witness_from_conditions (ht i) (hq i)
  have h_stratification_seq : ∀ i β, decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a i β) := fun i β => by
    rw [sieve_parameter_context.depth_n_equals_m (ht i).1 (ht i).2.1]
    obtain ⟨-, -, g, -, -, h_main_implication_2⟩ := ht i
    exact (h_main_implication_2 β).1
  have hω : w.tendsto_to_zero_transverse_tendsto (sieve_parameter_context.depth sc m).ω := S.thin.omega_is_valid
  obtain ⟨-, -, -, -, h_tau_le_j⟩ := power_log_error_term_bounds.power_and_bound_chain hT S.b_ge_one S.hc S.h_constant_bound_2 S.hc' S.h_sieve_bound_14
  have aeval_scaling_homogeneous_norm_and_integral_dependence := power_log_error_term_bounds.log_expression_dominated_by_lambda hT S.b_ge_one moller_column_decomposition hdc h_case S.h_constant_bound_2 S.hc' S.h_sieve_bound_14
  have find_spec_2 : (0 : ℝ) ≤ (sc.T ^ (c + 10))⁻¹ := by positivity
  have h_continuous_3 : (100 : ℝ) ≤ sc.T ^ (c + 10) := hT.trans (le_self_pow₀ analytic_approx (by omega))
  have h_e_s_in_j : (sc.T ^ (c + 10))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) h_continuous_3
  have left_kernel_of_one_minus_eps : ∀ p : ν × (L ≃ₐ[ℚ] L), ∃ J : w.approximation_structure_field_sieve_construction (sieve_parameter_context.depth sc m).ω p.2 (q p.1) (sieve_parameter_context.depth sc m).n
      (κ p.1 • a p.1 p.2) (2 * (sc.T ^ cH + 2))
      (B * sc.T ^ cH + w.supported_by_K_only * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (31 * (sc.T ^ (c + 10))⁻¹) (sieve_parameter_context.depth sc m).τ (31 * (sc.T ^ (c + 10))⁻¹),
      ∀ Z, J.Y Z = κ p.1 • (truncation_submodule h_card_mul_le S (cone_satisfaction p.1) p.2).Y Z := by
    rintro ⟨i, β⟩
    obtain ⟨analytic_function_properties, hJ1⟩ := rational_approximation_extension.extend_j_to_n_same_y w (sieve_find_coefficient_bound (cone_satisfaction i) β) (sieve_find_depth_minimal (cone_satisfaction i) (ht i) (hq i))
      (truncation_submodule h_card_mul_le S (cone_satisfaction i) β)
    obtain ⟨majorant_and_smoothness, hJ2⟩ := rational_approximation_extension.scaling_y_and_adjusting_parameters w (e₁ := (sc.T ^ (c + 10))⁻¹) analytic_function_properties (h_stratification_seq i β) (κ i) (hκ i) hω
      find_spec_2 (one_le_pow₀ analytic_approx) (by have := S.b_ge_one; positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)) (by positivity) aeval_scaling_homogeneous_norm_and_integral_dependence
    obtain ⟨modular_form_estimates, modular_estimates⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w (R' := 2 * (sc.T ^ cH + 2))
      (B' := B * sc.T ^ cH + w.supported_by_K_only * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (e' := 31 * (sc.T ^ (c + 10))⁻¹) (τ' := (sieve_parameter_context.depth sc m).τ) (ε' := 31 * (sc.T ^ (c + 10))⁻¹) majorant_and_smoothness
      le_rfl le_rfl (by linarith) (by show sc.τ ≤ _; rw [S.τ_eq]; exact h_tau_le_j) (by linarith)
    exact ⟨modular_form_estimates, fun Z => by rw [modular_estimates, hJ2 Z, hJ1]⟩
  choose J hJY using left_kernel_of_one_minus_eps
  let a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun p => κ p.1 • a p.1 p.2
  let restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun p => a' p ≠ 0
  have ha0 : ∀ p ∉ restrict_theta_to_j, a' p = 0 := fun p hp => by simpa [restrict_theta_to_j] using hp
  have hs : ∀ p, decreasing_truncated_sequence_prop (sieve_parameter_context.depth sc m).n (a' p) := fun p => (h_stratification_seq p.1 p.2).smul (κ p.1)
  have hN : (restrict_theta_to_j.card : ℝ) ≤ sc.T ^ 2 := by
    have h1 : restrict_theta_to_j.card ≤ Fintype.card (ν × (L ≃ₐ[ℚ] L)) := Finset.card_le_univ _
    rw [Fintype.card_prod, galois_group_card_eq_D_card_galois_sieve_construction] at h1
    calc (restrict_theta_to_j.card : ℝ) ≤ ((Fintype.card ν * Fintype.card w.D : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ν : ℝ) * Fintype.card w.D := by push_cast; ring
      _ ≤ sc.T * sc.T := mul_le_mul hν (hdc.trans h_case) (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  obtain ⟨hε, he⟩ := power_log_error_term_bounds.error_terms_bound_v2 (c := c) hT S.hc (Nat.cast_nonneg _) hN
  have pair_fst_arg : (1 : ℝ) ≤ 2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹ := by
    rw [div_inv_eq_mul]
    have h1 := one_le_pow₀ (n := cH) analytic_approx
    have h2 := one_le_pow₀ (n := c + 10) analytic_approx
    nlinarith
  have hB₀ : 0 ≤ B * sc.T ^ cH + w.supported_by_K_only * (sc.T ^ cH + 2) *
      Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹) := by
    have := S.b_ge_one
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg spec_map_comp_eq (by positivity)) (Real.log_nonneg pair_fst_arg))
  have pred_trace := good_reduction_element_construction.main_construction_good_reduction_element w (sc := sieve_parameter_context.depth sc m) hω restrict_theta_to_j ha0 hs (fun p => J p.1)
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) cH; linarith) hB₀ (by positivity) (by linarith)
    (by show _ + sc.e / 2 ≤ _; rw [S.minimal_poly_degree_equals_height]; exact hε) (by show _ ≤ sc.e; rw [S.minimal_poly_degree_equals_height]; exact he)
    (fun h1 => by
      show good_reduction_element_construction.parameter_bound_conditions _ _ _ _ _ _ sc.e sc.G sc.ω.Λ
      rw [S.minimal_poly_degree_equals_height, S.G_expand_sum]
      exact power_log_error_term_bounds.main_sieve_predicate_application hT S.b_ge_one moller_column_decomposition hdc h_case (by exact_mod_cast h1) hN S.h_constant_bound_2 S.hc' S.h_sieve_bound_14)
    X hX
  have existence_special_eigenvector : (span_of_finset_pairwise Finset.univ fun i => κ i • galois_sieve_construction_2.sieve_map_definition h_card_mul_le S (a i) (q i) (X i)) =
      span_of_finset_pairwise Finset.univ fun γ => span_of_finset_pairwise Finset.univ fun τ' =>
        if h : (γ, τ') ∈ restrict_theta_to_j then (J (γ, τ')).Y (X γ) else 0 := by
    congr 1
    funext γ
    rw [sieve_map_unfold h_card_mul_le S (cone_satisfaction γ), entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.scalar_mul_sum_commutes]
    congr 1
    funext τ'
    by_cases hl : (γ, τ') ∈ restrict_theta_to_j
    · rw [dif_pos hl, hJY (γ, τ')]
      have kernel_nonzero_2 : a γ τ' ≠ 0 := by
        intro h0
        simp only [restrict_theta_to_j, a', Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact hl (by rw [h0, _root_.smul_zero])
      rw [if_neg kernel_nonzero_2]
    · rw [dif_neg hl]
      have h0 : κ γ = 0 ∨ a γ τ' = 0 := by
        simp only [restrict_theta_to_j, a', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
        exact smul_eq_zero.1 hl
      rcases h0 with hk | ha
      · rw [hk, entropy_decomposition_determinant.normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]
      · rw [if_pos ha, entropy_decomposition_determinant.normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  rw [existence_special_eigenvector]
  exact pred_trace

open spectral_character_approximation.sieve_data_structure_spectral_character_approximation.galois_sieve_construction_2 in
def sieve_data_instance {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c cH c'' c' : ℕ} {B : ℝ} (h_card_mul_le : galois_sieve_existence_property L (c + 10) cH)
    (S : mirror_pair_structure w sc c cH c'' c' B) : sieve_data_structure_spectral_character_approximation w sc c B where
  sieve_map_definition := galois_sieve_construction_2.sieve_map_definition h_card_mul_le S
  eqv := by intro m q _ a ht hq; exact sieve_map_is_equivalence h_card_mul_le S ht hq
  apply_satisfies := by intro m q _ a X ht hq hX; exact constructed_object_satisfies_property_galois_sieve_construction h_card_mul_le S X ht hq hX
  fix := by intro m q _ a X ht hq hX; exact constructed_object_is_valid h_card_mul_le S X ht hq hX
  approx := by intro m q _ a X ht hq hX; exact constructed_object_variance_bound h_card_mul_le S X ht hq hX
  zero := by intro q _ X; exact constructed_object_zero_input_gives_zero h_card_mul_le S q X
  h_main_bound_8 := by
    intro ν _ _ m a q _ X κ hν ht hq hX hκ
    exact multi_index_weighted_sum_bound h_card_mul_le S m a q X κ hν ht hq hX hκ

theorem exists_sieve_data_with_parameters (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) (c : ℕ) (hc : 1 ≤ c) : ∃ c' : ℕ, c ≤ c' ∧
    ∀ (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (scale_params_3 : sieve_parameter_context) (T' : ℝ) (n' : ℕ) (B : ℝ),
      w.field_approximation_condition_field_sieve_construction scale_params_3.ω ⌊scale_params_3.lo⌋₊ (scale_params_3.T ^ c')⁻¹ → scale_params_3.Y ≤ 2 * scale_params_3.lo → scale_params_3.lo = (⌊scale_params_3.lo⌋₊ : ℝ) →
      100 ≤ T' → w.supported_by_K_only ^ 10 ≤ T' → T' ^ c' ≤ scale_params_3.T → 1 ≤ n' → (n' : ℝ) * Real.log scale_params_3.Y ≤ T' →
      1 ≤ B → B ^ c' ≤ scale_params_3.lo → (B * T') ^ c' ≤ scale_params_3.ω.Λ →
      ∃ (c'' : ℕ) (sc : sieve_parameter_context), c'' ≤ c' ∧ sc.ω = scale_params_3.ω ∧ sc.lo = scale_params_3.lo ∧ sc.Y = scale_params_3.Y ∧ sc.n = n' ∧
        sc.T = T' ∧ sc.e = (T' ^ c)⁻¹ ∧ sc.τ = (T' ^ c'')⁻¹ ∧ sc.G = B * T' ^ c'' ∧
        Nonempty (sieve_data_structure_spectral_character_approximation w sc c B) := by
  obtain ⟨cH, h_card_mul_le⟩ := hH (c + 10)
  refine ⟨21 * ((2 * cH + 5 * c + 50) + c), by omega, ?_⟩
  intro w scale_params_3 T' n' B volume_real_thin_eq hY hlo hT supported_by_k_3 h_indep_family_2 hn h_sep hB h_t_le_b hΛ
  have analytic_approx : (1 : ℝ) ≤ T' := by linarith
  have valuation_subring_integral : (0 : ℝ) < T' := by linarith
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation, h_matroid_closure_2, -⟩ := power_log_error_term_bounds.power_and_bound_chain (c'' := 2 * cH + 5 * c + 50) hT hB hc le_rfl
    le_rfl hΛ
  let sc : sieve_parameter_context := ⟨scale_params_3.ω, n', T', (T' ^ c)⁻¹, (T' ^ (2 * cH + 5 * c + 50))⁻¹, B * T' ^ (2 * cH + 5 * c + 50),
    scale_params_3.lo, scale_params_3.Y, scale_params_3.scaled_component_has, hn, h_sep, hT, h_matroid_closure_2, inv_pos.2 (pow_pos valuation_subring_integral _), hs1, inv_pos.2 (pow_pos valuation_subring_integral _),
    pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩
  have b_comp_c_le_one : 1 ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have h_conditional : cH ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have h_mul_le_26 : T' ^ cH ≤ scale_params_3.T ^ (21 * ((2 * cH + 5 * c + 50) + c)) := by
    have h1 : T' ^ cH ≤ T' ^ (21 * ((2 * cH + 5 * c + 50) + c)) := pow_le_pow_right₀ analytic_approx h_conditional
    have h2 : (1 : ℝ) ≤ scale_params_3.T := (one_le_pow₀ analytic_approx).trans h_indep_family_2
    exact (h1.trans h_indep_family_2).trans (le_self_pow₀ h2 (by omega))
  have S : galois_sieve_construction_2.mirror_pair_structure w sc c cH (2 * cH + 5 * c + 50) (21 * ((2 * cH + 5 * c + 50) + c)) B :=
    { hc := hc, sc_T_lower_bound := hT, bound_le_S := supported_by_k_3
      thin := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w (inv_anti₀ (pow_pos valuation_subring_integral _) h_mul_le_26) volume_real_thin_eq
      lo_is_nat_floor := hlo, Y_sandwich_bound := hY, b_ge_one := hB, h_power_bound_16 := h_t_le_b, h_sieve_bound_14 := hΛ, minimal_poly_degree_equals_height := rfl, τ_eq := rfl, G_expand_sum := rfl
      h_constant_bound_2 := le_rfl, hc' := le_rfl }
  exact ⟨2 * cH + 5 * c + 50, sc, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨sieve_data_instance h_card_mul_le S⟩⟩

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
