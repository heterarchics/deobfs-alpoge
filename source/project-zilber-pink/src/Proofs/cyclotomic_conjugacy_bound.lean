module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

theorem conjugacy_main_result (second_deriv_bound : closure_under_ring_maps_and_twists_gaussian_theta_transformations_3)
    (hdesc : ∀ g M : ℕ, coefficients_in_cyclotomic_subfield g M)
    (gaussian_transformations : ∀ (g M : ℕ) (hM : 0 < M), invariance_under_permuted_automorphism g M hM)
    (h_theta_vanishing : main_implication_vanishing_gaussian_theta_transformations_3) (h_proportional_twist : main_implication_proportional_twist_gaussian_theta_transformations_2)
    (hB : zero_locus_membership_prop) (hχ : nonvanishing_on_divisible_level) (hT : finset_preservation_under_sigma)
    (boolean_component_weight : theta_nonvanishing_gaussian_theta_transformations_4) (h_c_prime_2 : existence_of_zprime_for_related_matrices) (eval2_homogeneous_scaling_compatible_embedding_lifting : norm_and_identity_conditions)
    (upper_half_apply : main_implication_g_positive_gaussian_theta_transformations_2) (hhom : scaling_invariance_of_vanishing_gaussian_theta_transformations_2)
    (hprime : prime_ideal_condition) (trans_degree_exact : transcendence_degree_exact) (pair_eq_p : prime_ideal_equality_from_independence_gaussian_theta_transformations_2)
    (h_ai_preserved : algebraic_independence_preserved_under_ring_iso_gaussian_theta_transformations_2) (house_zero_eq_zero_house_function_and_theta_polynomials : base_case_g_zero) : uniform_bound_for_main_property := by
  intro g
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun M hM _ => house_zero_eq_zero_house_function_and_theta_polynomials M hM⟩
  obtain ⟨M₁, hM₁, h₁⟩ := h_proportional_twist hB hχ hT boolean_component_weight h_c_prime_2 eval2_homogeneous_scaling_compatible_embedding_lifting g
  refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
  have h_derivation_kernel : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h_derivation_kernel
  exact upper_half_apply hhom hprime trans_degree_exact pair_eq_p h_ai_preserved g M hM hg h2 h_derivation_kernel
    (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
      (h_theta_vanishing second_deriv_bound g M hM (hdesc g M) (gaussian_transformations g M hM)))

theorem conjugacy_from_periodicity (h_extra_24 : conditional_main_implication_gaussian_theta_transformations_2)
    (hcyc : galois_embedding_factorization_gaussian_theta_transformations_3) (hbij : equivariant_permutation_exists_gaussian_theta_transformations_2) (eval2_homogeneous_scaling_compatible_embedding_lifting : norm_and_identity_conditions)
    (hrefl : period_matrix_identity_simplification_gaussian_theta_transformations_2) (h_conditional_b : conditional_period_property_implication) (ring_hom_ext_via_adic_hausdorff : embedding_extension_exists_gaussian_theta_transformations_3)
    (hconj : uniform_bound_for_main_property)
    (hN : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → twisted_period_function_convergence g M hM)
    (hB : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ period_integral_bound g M hM N₁) : reduced_existence_statement := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hconj g
  obtain ⟨M₂, hM₂, h₂⟩ := hN g
  obtain ⟨M₃, h_m3_exists, h₃⟩ := hB g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨N₁, hN₁, hb⟩ := h₃ M hM d₃
  exact ⟨N₁, hN₁, h_extra_24 hcyc hbij eval2_homogeneous_scaling_compatible_embedding_lifting hrefl g M hM N₁ (h_conditional_b hcyc ring_hom_ext_via_adic_hausdorff g M hM (h₁ M hM d₁))
    (h₂ M hM d₂) hb⟩

end bounded_height_framework.gaussian_theta_transformations
