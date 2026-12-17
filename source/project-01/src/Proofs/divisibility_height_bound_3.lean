module
public import Proofs.theta_uniform_bounds
public import Proofs.theta_transform_local_properties
public import Proofs.level_annihilation_property
public import Proofs.transcendence_variant_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

def base_divisibility_condition : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_3 → theta_nonvanishing_gaussian_theta_transformations_5 → theta_equiv_is_affine → two_congruence_implies_lattice_membership →
    theta_equiv_implies_symplectic →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ), homogeneous_vanishing_implies_proportionality k → uniform_vanishing_bound_height_discriminant_degree_bounds m →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → symplectic_equivalence_implies_matrix_transform g M

def triple_product_divisibility : Prop :=
  theta_nonvanishing_gaussian_theta_transformations_5 → even_congruence_implies_lattice_membership → nonvanishing_theta_coefficient →
    ∀ g K₁ K₂ K₃ : ℕ, (∀ M : ℕ, 0 < M → 2 * K₁ ∣ M → symplectic_equivalence_implies_matrix_transform g M) →
      theta_transform_transformation_law g 2 K₂ → automorphy_factor_determinant_identity g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → invariant_scaling_equality g M

def double_product_divisibility : Prop :=
  even_congruence_implies_lattice_membership → nonvanishing_theta_coefficient →
    ∀ g K K₂ : ℕ, (∀ M : ℕ, 0 < M → 2 * K ∣ M → symplectic_equivalence_implies_matrix_transform g M) →
      continuous_theta_transform_law g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → continuous_deformation_property g M

def explicit_bound_formula_height_discriminant_degree_bounds (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (morphism_data_spectral_diophantine_framework B B' preserves_valuation_approximation_height_chain has_unit_determinant_submatrix ge_pow_two h_proximity : ℕ → ℕ) (g : ℕ) : ℕ :=
  4 * double_lcm_bound (composite_bound_formula_height_discriminant_degree_bounds morphism_data_spectral_diophantine_framework B B') (lcm_bound_expression k m fun _ N => 2 * N) g *
    (2 * max (B g) 1) * (2 * m g 2 (k g) * 4 * has_unit_determinant_submatrix g) *
    (4 * max (B' g) 1 * (2 * m g 2 (k g) * preserves_valuation_approximation_height_chain g)) * composite_bound_formula_height_discriminant_degree_bounds morphism_data_spectral_diophantine_framework B B' g * ge_pow_two g * h_proximity g

theorem main_divisibility_theorem_height_discriminant_degree_bounds
    (h_base_divisibility : base_divisibility_condition) (invariant_eq_proof : triple_product_divisibility)
    (double_product_div : double_product_divisibility) (h_doubling_symplectic : is_doubling_map_symplectic_property)
    (h_divisibility_implication : main_divisibility_implication) (h_eventual_div_by_2max : eventual_divisibility_by_2max)
    (h_div_by_four_max : eventual_divisibility_by_4max) (h_height_disc_bounds : combined_properties_implication_height_discriminant_degree_bounds)
    (h_four_div_implies : four_div_implies_target) (h_triple_bound_3 : triple_bound_convergence)
    (lcm_bound_prop : lcm_bound_satisfies_property_height_discriminant_degree_bounds) (h_main_implication_8 : main_implication_proposition_height_discriminant_degree_bounds)
    (h_divisibility_chain : divisibility_implication_chain) (h_regularity_implies : regularity_implies_property_proposition)
    (h_local_invertibility : local_invertibility_from_hypothesis_proposition) (h_conjecture : conjecture_a)
    (h_conj_b : conjecture_b) (h_conjecture_c : conjecture_c)
    (main_conjecture_hyp : main_implication_chain_conjecture) (secondary_conjecture : secondary_implication_conjecture)
    (h_denominator_annihilator : denominator_implies_weighted_annihilator)
    (hBD : weighted_homogeneous_linear_independence_bound) (h_two_congruence_lattice : two_congruence_implies_lattice_membership) (h_theta_affine : theta_equiv_is_affine)
    (h_theta_transformations_2 : theta_nonvanishing_gaussian_theta_transformations_5) (h_theta_deriv_indep : theta_derivative_linear_independence_gaussian_theta_transformations)
    {k : ℕ → ℕ} (hk : homogeneous_vanishing_implies_proportionality k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : uniform_vanishing_bound_height_discriminant_degree_bounds m) {morphism_data_spectral_diophantine_framework : ℕ → ℕ}
    (spectral_diophantine_witness : ∀ g, 0 < morphism_data_spectral_diophantine_framework g ∧ ∀ M : ℕ, 0 < M → morphism_data_spectral_diophantine_framework g ∣ M → frame_existence_height_discriminant_degree_bounds g M)
    {c : ℕ → ℝ} (hc : positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → nonvanishing_theta_solution_existence g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → uniform_bound_and_exponential_decay g (c g) M) {preserves_valuation_approximation_height_chain : ℕ → ℕ}
    (contrapositive_vanishing_witt_vector : ∀ g, 0 < preserves_valuation_approximation_height_chain g ∧ continuous_theta_transform_law g 2 (preserves_valuation_approximation_height_chain g)) {has_unit_determinant_submatrix : ℕ → ℕ}
    (hKs : ∀ g, 0 < has_unit_determinant_submatrix g ∧ automorphy_factor_determinant_identity g (has_unit_determinant_submatrix g)) {ge_pow_two : ℕ → ℕ}
    (h_covering_condition : ∀ g, 0 < ge_pow_two g ∧ ∀ M : ℕ, 0 < M → ge_pow_two g ∣ M → ideal_containment_property_gaussian_theta_transformations g M)
    {h_proximity : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h_null_space_bound : level_denominator_property h_proximity D) :
    level_function_existence (explicit_bound_formula_height_discriminant_degree_bounds k m morphism_data_spectral_diophantine_framework B B' preserves_valuation_approximation_height_chain has_unit_determinant_submatrix ge_pow_two h_proximity) D := by
  have hχ : nonvanishing_on_divisible_level := nonvanishing_on_divisible_level_holds
  have h_witness_97 : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3 := homogeneous_poly_span_dim_bound_gaussian_theta_transformations_2
  have hprime : prime_ideal_condition := analyticity_implies_prime_ideal theta_function_analytic_on_univ
  have trans_degree_exact : transcendence_degree_exact := chain_to_transcendence_degree_gaussian_theta_transformations_3 theta_function_analytic_on_univ
    theta_quasi_periodicity_main h_theta_deriv_indep h_witness_97
  have h_congruence_lattice : even_congruence_implies_lattice_membership := trivial_congruence_lattice_implication h_two_congruence_lattice h_theta_transformations_2
  have implication_chain_17 : nonvanishing_theta_coefficient := main_theorem_four_consequence h_theta_transformations_2
  have affine_theta_formula : affine_theta_transform_formula := main_theorem_61
    riemann_theta_function_differentiable h_theta_transformations_2 h_two_congruence_lattice theta_quasi_periodicity_main
    quasi_periodicity_implies_exp_form_gaussian_theta_transformations_2
  have hJ2 : theta_equiv_implies_symplectic :=
    theta_equivalence_implies_symplectic theta_quasi_periodicity_main h_theta_transformations_2 affine_theta_formula
  have hU : ∀ g : ℕ, rational_matrix_uniqueness g :=
    main_result_21 fourier_uniqueness_theorem
  have h_morphism_result := h_triple_bound_3 h_eventual_div_by_2max h_div_by_four_max h_height_disc_bounds (weighted_homogeneous_bound_implies_ideal_generation hBD) morphism_data_spectral_diophantine_framework B B' c spectral_diophantine_witness hc hB hB'
  have hm0 : ∀ g, 0 < m g 2 (k g) := fun g => (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).1
  have h_c_prime_4 : implies_height_discriminant_degree_bounds_2 (lcm_bound_expression k m fun _ N => 2 * N) := fun g =>
    ⟨Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num), fun M hM hd =>
      h_divisibility_implication theta_modular_transformation_proportionality h_theta_transformations_2 h_theta_affine h_two_congruence_lattice hJ2 implication_chain_17 k m (fun _ N => 2 * N) hk hm
        h_doubling_symplectic g M hM ((Nat.dvd_lcm_left _ _).trans hd) ((Nat.dvd_lcm_right _ _).trans hd)⟩
  have hconj := lcm_bound_prop h_four_div_implies hprime trans_degree_exact h_theta_transformations_2 _ _ h_morphism_result h_c_prime_4
  have h_eval_identity : ∀ (g M : ℕ) (hM : 0 < M), automorphism_evaluation_identity g M hM := fun g M hM =>
    main_implication_vanishing_transfer g M hM
      (main_result_implication g M hM (theta_main_result (g := g) (M := M))
        (main_result_gaussian_theta_transformations_16 g M) (hU g) (galois_compatibility_property_unconditional g M hM))
  intro g
  have corollary_Q : 0 < composite_bound_formula_height_discriminant_degree_bounds morphism_data_spectral_diophantine_framework B B' g := by
    unfold composite_bound_formula_height_discriminant_degree_bounds; have := (spectral_diophantine_witness g).1; positivity
  have hs0 : 0 < lcm_bound_expression k m (fun _ N => 2 * N) g :=
    Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num)
  have hc0 : 0 < double_lcm_bound (composite_bound_formula_height_discriminant_degree_bounds morphism_data_spectral_diophantine_framework B B') (lcm_bound_expression k m fun _ N => 2 * N) g := by
    unfold double_lcm_bound; exact Nat.mul_pos two_pos (Nat.lcm_pos four_pos (Nat.lcm_pos corollary_Q hs0))
  refine ⟨?_, fun M hM hd => ?_⟩
  · unfold explicit_bound_formula_height_discriminant_degree_bounds
    have := hm0 g; have := (contrapositive_vanishing_witt_vector g).1; have := (hKs g).1; have := (h_covering_condition g).1; have := (h_null_space_bound g).1
    positivity
  set continuity_law_structure := double_lcm_bound (composite_bound_formula_height_discriminant_degree_bounds morphism_data_spectral_diophantine_framework B B') (lcm_bound_expression k m fun _ N => 2 * N) g
  set bounded_mv_polynomial_norm := composite_bound_formula_height_discriminant_degree_bounds morphism_data_spectral_diophantine_framework B B' g with h_good_bundle
  set Z := 2 * max (B g) 1
  set W := 2 * m g 2 (k g) * 4 * has_unit_determinant_submatrix g
  set P := 4 * max (B' g) 1 * (2 * m g 2 (k g) * preserves_valuation_approximation_height_chain g)
  have hd' : 4 * continuity_law_structure * Z * W * P * bounded_mv_polynomial_norm * ge_pow_two g * h_proximity g ∣ M := hd
  have h4 : 4 ∣ M := dvd_trans ⟨continuity_law_structure * Z * W * P * bounded_mv_polynomial_norm * ge_pow_two g * h_proximity g, by ring⟩ hd'
  have hLc : continuity_law_structure ∣ M := dvd_trans ⟨4 * Z * W * P * bounded_mv_polynomial_norm * ge_pow_two g * h_proximity g, by ring⟩ hd'
  have morphism_evaluation_at_points : Z ∣ M := dvd_trans ⟨4 * continuity_law_structure * W * P * bounded_mv_polynomial_norm * ge_pow_two g * h_proximity g, by ring⟩ hd'
  have hW : W ∣ M := dvd_trans ⟨4 * continuity_law_structure * Z * P * bounded_mv_polynomial_norm * ge_pow_two g * h_proximity g, by ring⟩ hd'
  have hP : P ∣ M := dvd_trans ⟨4 * continuity_law_structure * Z * W * bounded_mv_polynomial_norm * ge_pow_two g * h_proximity g, by ring⟩ hd'
  have h_good_structure_bound : bounded_mv_polynomial_norm ∣ M := dvd_trans ⟨4 * continuity_law_structure * Z * W * P * ge_pow_two g * h_proximity g, by ring⟩ hd'
  have h_dvd_covering : ge_pow_two g ∣ M := dvd_trans ⟨4 * continuity_law_structure * Z * W * P * bounded_mv_polynomial_norm * h_proximity g, by ring⟩ hd'
  have h_dvd_2 : h_proximity g ∣ M := dvd_trans ⟨4 * continuity_law_structure * Z * W * P * bounded_mv_polynomial_norm * ge_pow_two g, by ring⟩ hd'
  have morphism_divisibility : morphism_data_spectral_diophantine_framework g ∣ M :=
    dvd_trans ⟨2 * max (B g) 1 * (4 * max (B' g) 1), by rw [h_good_bundle]; unfold composite_bound_formula_height_discriminant_degree_bounds; ring⟩ h_good_structure_bound
  have bound_le_m : B' g ≤ M := by
    have h1 : 4 * max (B' g) 1 ∣ M := dvd_trans ⟨2 * m g 2 (k g) * preserves_valuation_approximation_height_chain g, by ring⟩ hP
    have h2 := Nat.le_of_dvd hM h1
    have h3 := le_max_left (B' g) 1
    omega
  have sympl_equiv_all : ∀ M' : ℕ, 0 < M' → 2 * m g 2 (k g) ∣ M' → symplectic_equivalence_implies_matrix_transform g M' :=
    h_base_divisibility theta_modular_transformation_proportionality h_theta_transformations_2 h_theta_affine h_two_congruence_lattice hJ2 k m hk hm g
  have h_theta_transform_law : theta_transform_transformation_law g 2 4 := fun M' h0 h1 h2 =>
    (h_doubling_symplectic g 2 le_rfl).2 M' h0 h1 h2
  have h_filter_cond : frame_existence_height_discriminant_degree_bounds g M := (spectral_diophantine_witness g).2 M hM morphism_divisibility
  have h_val_cj_eq_cprime : index_map_existence g M :=
    h_eventual_div_by_2max symplectic_action_well_definedness_instance theta_transform_conjecture_holds main_theorem_gaussian_theta_transformations_7
      g (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM morphism_evaluation_at_points
  have discriminant_degree_bound : zero_locus_membership_height_discriminant_degree_bounds g M := (h_morphism_result g).2 M hM h_good_structure_bound
  have h_invariant_scaling : invariant_scaling_equality g M :=
    invariant_eq_proof h_theta_transformations_2 h_congruence_lattice implication_chain_17 g (m g 2 (k g)) 4 (has_unit_determinant_submatrix g) sympl_equiv_all h_theta_transform_law (hKs g).2 M hM hW
  have h_deform_prop : continuous_deformation_property g M :=
    double_product_div h_congruence_lattice implication_chain_17 g (m g 2 (k g)) (preserves_valuation_approximation_height_chain g) sympl_equiv_all (contrapositive_vanishing_witt_vector g).2 M hM
      (dvd_trans ⟨4 * max (B' g) 1, by ring⟩ hP)
  have hbdd : compact_factorization_property g M :=
    h_conjecture_c continuous_on_nonvanishing_set_holds theta_transformation_property_placeholder h_theta_transformations_2 g (c g)
      (hc g).1 (hc g).2 (B' g) (fun M' h => hB' g M' h) M hM h4 bound_le_m
  have box_extension_bound : approximation_near_reference g M :=
    h_conj_b continuous_on_nonvanishing_set_holds g M hM hbdd h_deform_prop
  have hwc : continuity_on_domain g M :=
    secondary_conjecture main_theorem_gaussian_theta_transformations_7 g M hM h_invariant_scaling discriminant_degree_bound box_extension_bound
  have h_pred_trace_3 : local_invertibility_condition g M := h_local_invertibility main_theorem_gaussian_theta_transformations_7 g M hM h_filter_cond h_val_cj_eq_cprime
  have hcov : zero_locus_image_containment g M := h_conjecture hχ g M hM h4 discriminant_degree_bound box_extension_bound
  have hgp : nonvanishing_polynomial_existence_height_discriminant_degree_bounds g M := h_regularity_implies hχ ideal_primality_conjecture_holds
    (main_result_130 main_theorem_gaussian_theta_transformations_13
      generic_finiteness_main_result fiber_cardinality_upper_semi_continuity_instance dimension_bound_from_local_parametrization_gaussian_theta_transformations_2
      generic_property_holds_almost_everywhere
      (prime_to_monic_implication_gaussian_theta_transformations_2 prime_ideal_transfer_unconditional
        (closed_to_monic_implication_gaussian_theta_transformations_2 closed_set_generic_injectivity_instance
          monic_zero_locus_separation_gaussian_theta_transformations_2))
      generic_separation_property_holds generic_membership_from_parametrization_gaussian_theta_transformations_2) g M hM h4 h_pred_trace_3 hcov
  obtain ⟨hD0, hden⟩ := (h_null_space_bound g).2 M hM h_dvd_2
  have h_annihilation : monic_polynomial_annihilation_property_gaussian_theta_transformations g M := fun I => by
    obtain ⟨q, hq, -, hrel⟩ := hden I
    exact ⟨q, hq, hrel⟩
  have h_bounded_coeff_poly : bounded_coefficient_polynomial_existence g M :=
    main_conjecture_hyp (hilbert_irreducibility_bound_implies_prop
        (polynomialization_implies_bound_gaussian_theta_transformations_3 main_continuous_root_polynomialization_holds))
      main_result_holds ideal_primality_conjecture_holds nonvanishing_of_sigma_function_gaussian_theta_transformations_2
      theta_function_analytic_on_univ main_theorem_gaussian_theta_transformations_9 hχ g M hM h4 h_annihilation h_invariant_scaling hwc hgp
  have h_ring_coeff_poly : ring_coefficient_polynomial_existence g M :=
    h_main_implication_8 (fun g M => main_result_from_hypotheses_gaussian_theta_transformations
      (theta_main_result (g := g) (M := M)) (main_result_gaussian_theta_transformations_16 g M) (hU g))
      g M hM h_bounded_coeff_poly
  have submodule_bounded_integer_generator : twisted_period_function_convergence g M hM :=
    h_divisibility_chain h_eval_identity (is_gaussian_theta_transformations transcendence_basis_coefficient_realization_gaussian_theta_transformations_3)
      (final_reduction_chain_theorem
        (main_result_187 theta_function_analytic_on_univ zero_set_of_analytic_function_is_null)
        jacobian_determinant_identity_gaussian_theta_transformations_2 theta_function_analytic_on_univ)
      (transcendence_degree_implies_basis_existence trans_degree_exact) nonvanishing_of_sigma_function_gaussian_theta_transformations_2 root_of_unity_in_embedding_range_gaussian_theta_transformations_2
      galois_embedding_factorization_gaussian_theta_transformations_2 embedding_extension_exists_gaussian_theta_transformations_2 hχ g M hM h4 h_ring_coeff_poly ((h_covering_condition g).2 M hM h_dvd_covering) h_val_cj_eq_cprime
  have commutator_in_r : period_integral_bound g M hM (D g M) :=
    integrality_main_period_property kahler_wedge_scaling_identity_gaussian_theta_transformations_3 kahler_wedge_multilinearity_gaussian_theta_transformations_3
      period_lattice_generation_instance period_base_change_compatibility_holds period_nonvanishing_injection_instance main_result_87
      main_result_144 hχ g M hM (D g M) h4 (h_denominator_annihilator g M (D g M) hD0 hden)
  exact ⟨hD0, conditional_main_implication_holds galois_embedding_factorization_gaussian_theta_transformations_2 equivariant_permutation_exists_gaussian_theta_transformations_3
    instance_gaussian_theta_transformations_6 period_matrix_identity_simplification_gaussian_theta_transformations_3 g M hM (D g M)
    (conditional_period_property_implication_main galois_embedding_factorization_gaussian_theta_transformations_2 embedding_extension_exists_gaussian_theta_transformations_2 g M hM
      ((hconj g).2 M hM hLc)) submodule_bounded_integer_generator commutator_in_r⟩

theorem implies_height_discriminant_degree_bounds_3 {L : ℕ → ℕ} {N : ℕ → ℕ → ℕ}
    (h : level_function_existence L N) : reduced_existence_statement := fun g =>
  ⟨L g, (h g).1, fun M hM hd => ⟨N g M, ((h g).2 M hM hd).1, ((h g).2 M hM hd).2⟩⟩

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds
