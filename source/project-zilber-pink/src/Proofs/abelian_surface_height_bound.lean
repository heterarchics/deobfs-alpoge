module

public import Proofs.gaussian_theta_fderiv
public import Proofs.meromorphic_function_field_extension
public import Proofs.fraction_field_ideal_property
public import Proofs.theta_lattice_uniqueness

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField IsDedekindDomain Module

lemma ereal_mul_le_cancel_left {n y : ℝ} (hn : 0 < n) {x : EReal}
    (h : (n : EReal) * x ≤ ((n * y : ℝ) : EReal)) : x ≤ (y : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (le_of_mul_le_mul_left h hn)
  | top =>
    rw [EReal.coe_mul_top_of_pos hn] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))

theorem galois_discriminant_bound (h : implication_chain_discriminant)
    (hT : discriminant_bound_with_ramified_primes) : discriminant_bound_gaussian_theta_transformations_2 :=
  h hT

theorem height_bound_under_morphism_from_scaling (hA : local_factor_scaling) (hB : sum_local_factor_scaling) :
    height_bound_under_morphism_gaussian_theta_transformations := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hc hf
  exact (hB K L (fun w => m.global_height_at_place w) (fun w' => m'.global_height_at_place w')
    fun w w' h => hA g K L E E' φ hφ hE m m' hm hm' hc hf w w' h).le

theorem height_lower_bound_from_lifting_and_scaling (h : implication_chain_height_lower) (h₁ : morphism_lifting_property)
    (h₂ : embedding_sum_scaling_gaussian_theta_transformations) (h₃ : height_bound_under_morphism_gaussian_theta_transformations) : height_lower_bound_lifting :=
  h h₁ h₂ h₃

theorem abelian_surface_height_bound_gaussian_theta_transformations_3 (hθ : epsilon_height_bound_conjecture) (h₁ : main_existence_statement_gaussian_theta_transformations_2)
    (h₂ : main_conclusion_statement_gaussian_theta_transformations) (h₃ : height_lower_bound_lifting)
    (h₄ : discriminant_bound_gaussian_theta_transformations_2) (h₅ : integrality_range_property)
    (h₆ : algebraic_independence_transfer_gaussian_theta_transformations_2) : abelian_surface_height_bound_gaussian_theta_transformations_2 := by
  intro g ε hε d
  obtain ⟨M₀, h_continuous_bound, h_theta_4⟩ := hθ g ε hε
  have hM : 0 < 8 * M₀ := by positivity
  obtain ⟨D, hD, subfield_membership_2⟩ := h₁ (8 * M₀) hM (dvd_mul_right 8 M₀) g d
  obtain ⟨local_chart_structure_nonvanishing_interpolation, h_finrank_bound_5⟩ := h₄ D d
  choose h_chart_nonvanishing h_norm_bound_21 using fun d' => h_theta_4 (8 * M₀) hM (dvd_mul_left M₀ 8) d'
  refine ⟨(g + ε) * |local_chart_structure_nonvanishing_interpolation| + ∑ d' ∈ Finset.range (D * d + 1), |h_chart_nonvanishing d'|, ?_⟩
  intro K _ A hd hg every_mv_polynomial_is_bounded S hS m hm
  obtain ⟨σ, Ω, sym_implies, h_g_d_c⟩ := every_mv_polynomial_is_bounded
  subst hg
  obtain ⟨L, _, _, _, j, i, y, l_prime_exists, total_coeff_degree, hi, hy, hζ, bound_helper, hunr⟩ := subfield_membership_2 K A σ Ω S hd rfl sym_implies h_g_d_c hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω sym_implies h_g_d_c L j i y hi hy bound_helper
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.functionField_abelian_scheme_morphisms (intermediate_field_from_ratio hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, eval_ne_zero_2⟩ := id h_g_d_c
  have h_ih_result_6 := h₆ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω U t u N sym_implies eval_ne_zero_2 L j i y hi hy bound_helper
  have hL := h_norm_bound_21 (finrank ℚ L) Ω sym_implies L i y rfl hy hζ h_ih_result_6 F ρ hρ m' hm'
  have hdisc := h_finrank_bound_5 K L hd total_coeff_degree S hunr
  have tower_degree_lower_bound : finrank ℚ L ≤ D * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d total_coeff_degree
  have finrank_sum_bound_2 : |h_chart_nonvanishing (finrank ℚ L)| ≤ ∑ d' ∈ Finset.range (D * d + 1), |h_chart_nonvanishing d'| :=
    Finset.single_le_sum (f := fun d' => |h_chart_nonvanishing d'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le tower_degree_lower_bound))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set T := ∑ d' ∈ Finset.range (D * d + 1), |h_chart_nonvanishing d'|
  set n : ℝ := (finrank K L : ℝ) with n_def
  set B : ℝ := (A.dim : ℝ) + ε
  have hB : 0 ≤ B := by positivity
  have h_l1_norm_height : B * local_chart_structure_nonvanishing_interpolation ≤ B * |local_chart_structure_nonvanishing_interpolation| := mul_le_mul_of_nonneg_left (le_abs_self local_chart_structure_nonvanishing_interpolation) hB
  have h_theta_le : h_chart_nonvanishing (finrank ℚ L) ≤ T := (le_abs_self _).trans finrank_sum_bound_2
  have h_prod_bound : 0 ≤ B * |local_chart_structure_nonvanishing_interpolation| + T := add_nonneg (mul_nonneg hB (abs_nonneg _))
    ((abs_nonneg _).trans finrank_sum_bound_2)
  have finrank_eq_3 : B * Real.log |(discr L : ℝ)| + h_chart_nonvanishing (finrank ℚ L) ≤ n * (B * X + (B * |local_chart_structure_nonvanishing_interpolation| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (n * X + local_chart_structure_nonvanishing_interpolation) := mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (n : EReal) * m.adjusted_height ≤ ((n * (B * X + (B * |local_chart_structure_nonvanishing_interpolation| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 finrank_eq_3))
  exact ereal_mul_le_cancel_left (by linarith) key

theorem global_analytic_independence_property_gaussian_theta_transformations_3 (hD : dense_preimage_property)
    (hE : density_implies_approximation_gaussian_theta_transformations_2) (hU : uniqueness_of_approximation_gaussian_theta_transformations)
    (left_kernel_of_one_minus_eps : linear_independence_vanishing_gaussian_theta_transformations) : global_analytic_independence_property_gaussian_theta_transformations_2 := by
  intro F _ A σ U t u N M hM hu hN
  exact ⟨hE hD F A σ U t u N M hM hu hN, hU F A σ U t u N M hM hu hN, left_kernel_of_one_minus_eps F A σ U t u N M hM hu hN⟩

theorem homogeneous_rational_function_property_gaussian_theta_transformations_4 (hD : dense_preimage_property) (hL : differentiability_of_periodic_function)
    (frac_field_prop : fraction_field_ideal_property) (h_intro_var_61 : fraction_field_implies_main)
    (subalgebra_le_e : log_automorphic_factorization) (hqa : combined_automorphic_implication)
    (hqb : exponential_function_existence) (hLP : theta_constant_property) (complexification_tensor_lift_2 : theta_transformation_property_gaussian_theta_transformations_5)
    (h_witness_60 : theta_differentiability_and_functional_eq) (h_finrank_le_s : theta_spanning_property_gaussian_theta_transformations_3)
    (h_product_formula : product_formula_prop_gaussian_theta_transformations) (hKC : theta_uniqueness_conjecture)
    (h_k_prop : theta_implies_main)
    (h_main_implication_4 : main_implication_chain_gaussian_theta_transformations_2) (h_theta_implication : theta_main_implication)
    (hqc : theta_properties_to_homogeneous_representation) (hq : main_chain_proposition)
    (h_local_meromorphic : local_meromorphic_implies_function_field) (h_global_meromorphic : global_meromorphic_extension)
    (final_conclusion_2 : final_conclusion_chain_gaussian_theta_transformations) (hr : main_implication_chain_gaussian_theta_transformations_8)
    (hc : extended_implication_chain_gaussian_theta_transformations) : homogeneous_rational_function_property_gaussian_theta_transformations_2 :=
  have hPQ := hq (hqa (h_intro_var_61 frac_field_prop) subalgebra_le_e) hqb (hqc hLP complexification_tensor_lift_2 (h_theta_implication h_witness_60 h_finrank_le_s (h_main_implication_4 h_product_formula (h_k_prop hKC))))
  have h_adjoin_le_q := hr hD (final_conclusion_2 hD (h_local_meromorphic hD) h_global_meromorphic)
  hc hL hPQ h_adjoin_le_q

theorem abelian_surface_height_bound_full (hθ : epsilon_height_bound_conjecture) (h₁ : main_existence_statement_gaussian_theta_transformations_2)
    (hb : theta_ratio_linear_combination_property) (hgen : homogeneous_rational_function_property_gaussian_theta_transformations_2) (hD : dense_preimage_property)
    (hT : discriminant_bound_with_ramified_primes)
    (hL : differentiability_of_periodic_function) (hP : ideal_is_prime_gaussian_theta_transformations_4) (hN : zero_monomial_not_in_ideal_gaussian_theta_transformations_4)
    (hH : homogeneous_component_in_ideal_gaussian_theta_transformations_2)
    (hE : density_implies_approximation_gaussian_theta_transformations_2) (hU' : density_implies_uniqueness)
    (hCD : tensor_product_is_domain_gaussian_theta_transformations) (h_symplectic_invariance : transcendence_degree_bound_gaussian_theta_transformations_3) (h_domain_degree : domain_and_degree_implication)
    (h_diff_implies_strict : differentiable_implies_strict_fderiv_gaussian_theta_transformations_3) (h_weighted_bound_5 : nonvanishing_fderiv_on_affine_open_gaussian_theta_transformations_2)
    (h_intro_22 : main_implication_chain_gaussian_theta_transformations_11) (h_degree_trivial : degree_trivialization_implication)
    (h_image_subset : implies_main_result_gaussian_theta_transformations) (left_kernel_of_one_minus_eps : function_independence_implies_coefficient_independence_gaussian_theta_transformations_2)
    (hd : main_implication_chain_one_gaussian_theta_transformations)
    (hm : morphism_lifting_property) (he : embedding_sum_scaling_gaussian_theta_transformations) (hA : local_factor_scaling)
    (hB : sum_local_factor_scaling) (hO : implication_chain_height_lower) (hU : implication_chain_discriminant)
    (h₅ : integrality_range_property) (h_chain_gaussian : main_implication_chain_two_gaussian_theta_transformations_3) : abelian_surface_height_bound_gaussian_theta_transformations_2 :=
  have mem_v_all := h_degree_trivial hCD (h_domain_degree hCD h_symplectic_invariance) (h_intro_22 h_diff_implies_strict h_weighted_bound_5)
  have boolean_component_weight := global_analytic_independence_property_gaussian_theta_transformations_3 hD hE (hU' hD) (left_kernel_of_one_minus_eps (h_image_subset mem_v_all))
  abelian_surface_height_bound_gaussian_theta_transformations_3 hθ h₁ (hd hL hP hN boolean_component_weight hb hgen h₅)
    (height_lower_bound_from_lifting_and_scaling hO hm he (height_bound_under_morphism_from_scaling hA hB))
    (galois_discriminant_bound hU hT) h₅ (h_chain_gaussian hL hH boolean_component_weight hb h₅)

end bounded_height_framework.gaussian_theta_transformations
