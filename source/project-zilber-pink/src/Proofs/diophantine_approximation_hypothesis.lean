import Proofs.kernel_seminorm_triangle
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open matrix_quadratic_form_bounds (triplet_structure matrix_over chain_threshold_structure)
theorem hypothesis_b_unconditional : hypothesis_b_prop := by
  intro hS hD η hη D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ h_k_g_snd n
  obtain ⟨sigma_embedding_s_component, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (sigma_embedding_s_component + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t h_discriminant_3 hn hBC h_poly_comb_prop Γ Y B h_intro_var_3 k k₀ κ f u₀ hk₀ hB hT h_measure_bound_4 h_u0_le_u h_remaining_11
  have differentiability_of_matrix_determinant : |(transpose_relation D.L ℤ).det| ≤ (X : ℤ) := by unfold theta_functoriality at hBC; exact hBC.2.2.2.2.1
  have hdc_2 := hD' D X hn h_discriminant_3 differentiability_of_matrix_determinant
  have hSc := hS' D ι X t h_discriminant_3 hn hBC h_poly_comb_prop Γ Y B h_intro_var_3
  have hermitian_matrix_eq : cS + 1 ≤ (2 * cS + 10) * (sigma_embedding_s_component + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have transition_matrix_existence : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have h_alg_map_in_e : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h_frobenius_defect_eq : ∀ (K κ' : ℕ) (C : ℝ) (w : vec_2 D.n ℝ → ℂ), 0 < K → 1 ≤ C → poly_degree_bound_structure D Γ 1 K w →
      (∀ y ∈ D.X, p_adic_norm_formula D K w y ≤ C) → ∀ y ∈ D.X, ¬ section_data D ((X + Y + 1 + K + κ' + 2) ^ sigma_embedding_s_component) y →
        p_adic_norm_formula D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy h_log_height_bound_2
    have valuation_compat_2 : 0 < C := by linarith
    have cost_bound_scaled : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg valuation_compat_2.le]
    have hb : ∀ y ∈ symplectic_structure D (over_morphism_component_properties 1), p_adic_norm_formula D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [seminorm_scalar_multiplication, cost_bound_scaled]
      exact (inv_mul_le_iff₀ valuation_compat_2).mpr (by linarith [hwb y (mem_ball_iff_mem_X.mp hy)])
    have := hdc_2 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) h_intro_var_3 (domain_trivial_automorphic D) (mul_one _) rational_one_satisfies_predicate hK0
      (automorphic_scalar_closed hw _) hb y (mem_ball_iff_mem_X.mpr hy) h_log_height_bound_2
    rw [seminorm_scalar_multiplication, cost_bound_scaled] at this
    exact (inv_mul_le_iff₀ valuation_compat_2).mp this
  have h_no_section : ∀ y, ¬ section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y →
      ¬ section_data D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y := by
    intro y h h'
    exact h (truncation_monotone_in_level (Nat.pow_le_pow_left (by omega) _) h')
  have h_ring_expand : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k (f i l) y ≤ 1 := by
    unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation at h_measure_bound_4; exact h_measure_bound_4
  have g_in_closure : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [seminorm_product_multiplicativity]
    have a := h_remaining_11 y (mem_ball_implies_mem_X hy)
    have b := h_ring_expand i l hl y hy
    have c0 := kernel_nonneg_descent_approximation_framework D k₀ u₀ y
    have c1 := kernel_nonneg_descent_approximation_framework D k (f i l) y
    nlinarith
  have h_bound_instance : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l),
      ¬ section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y →
        p_adic_norm_formula D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy h_log_height_bound_2
    rw [seminorm_product_multiplicativity]
    have a := h_frobenius_defect_eq k₀ (2 * κ + 2 * cS + 3) 1 u₀ transition_matrix_existence le_rfl h_u0_le_u h_remaining_11 y (mem_ball_implies_mem_X hy) (h_no_section y h_log_height_bound_2)
    have b := h_ring_expand i l hl y hy
    have c1 := kernel_nonneg_descent_approximation_framework D k (f i l) y
    rw [one_mul] at a
    calc p_adic_norm_formula D k₀ u₀ y * p_adic_norm_formula D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have h_threshold_le_t : bounded_commutator_data D (integrality_conditions_main ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    fourier_approximation_product_weight (fourier_approximation_monotone_in_T hT (Nat.pow_le_pow_right hsB (by omega))) h_u0_le_u
  have h_omega_bound : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component + 2) ^ cS ≤ B :=
    le_trans (nat_power_inequality_descent_approximation_framework (X + Y) k k₀ κ cS sigma_embedding_s_component) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  try have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq hE
  have mu_prime_at_base : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_bound_by_half_pow cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, poly_degree_bound_structure D Γ 1 (k₀ + k) v ∧
      (∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y →
        p_adic_norm_formula D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, zero_automorphic, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact g_in_closure i l hl y hy
      · rw [kernel_zero_fn_eq_zero]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, boolean_component_weight, hv1, global_presentation_existence_conjecture_trivial⟩ := ih (by omega)
      have height_product_bound := fourier_approximation_scaled_difference h_threshold_le_t boolean_component_weight ((2 : ℂ) ^ j)
      have h_l_bound_2 : bounded_by_constant_descent_approximation_framework D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation
        intro i l hl y hy
        rw [seminorm_scalar_multiplication, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * p_adic_norm_formula D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, select_local_pick_structure, hu2⟩ := hSc (k₀ + k) _ _ h_alg_map_in_e h_omega_bound height_product_bound h_l_bound_2
      unfold holds_free_lattice_evaluation at hu2
      have h_subset_7 : ∀ y ∈ D.X, ¬ section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y →
          p_adic_norm_formula D (k₀ + k) u y ≤ E := by
        intro y hy h_log_height_bound_2
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact h_frobenius_defect_eq (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [select_local_pick_structure y hy]) y hy h_log_height_bound_2
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, automorphic_sum_closed boolean_component_weight (automorphic_scalar_closed hu _), fun i l hl y hy => ?_,
        fun y hy h_log_height_bound_2 => ?_⟩
      · by_cases h_log_height_bound_2 : section_data D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ sigma_embedding_s_component) y
        · have h2 : p_adic_norm_formula D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy h_log_height_bound_2
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : p_adic_norm_formula D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * p_adic_norm_formula D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold p_adic_norm_formula; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := h_bound_instance i l hl y hy h_log_height_bound_2
          have b := global_presentation_existence_conjecture_trivial y (mem_ball_implies_mem_X hy) h_log_height_bound_2
          have c := h_subset_7 y (mem_ball_implies_mem_X hy) h_log_height_bound_2
          have s1 := kernel_sub_triangle_ineq D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := seminorm_triangle_inequality_descent_approximation_framework D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [seminorm_scalar_multiplication, hn2] at s2
          have house_pow_le_pow_house : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have q_bracket_bound : (2⁻¹ : ℝ) ^ j * p_adic_norm_formula D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have pm_identity : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 mu_prime_at_base
          nlinarith
      · have b := global_presentation_existence_conjecture_trivial y hy h_log_height_bound_2
        have c := h_subset_7 y hy h_log_height_bound_2
        have s2 := seminorm_triangle_inequality_descent_approximation_framework D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [seminorm_scalar_multiplication, hn2] at s2
        have q_bracket_bound : (2⁻¹ : ℝ) ^ j * p_adic_norm_formula D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, boolean_component_weight, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, boolean_component_weight, ?_⟩
  unfold bounded_by_constant_descent_approximation_framework holds_free_lattice_evaluation
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (half_pow_le_exp_neg_nat κ)
end almost_complex_lattice_automorphic.descent_approximation_framework
