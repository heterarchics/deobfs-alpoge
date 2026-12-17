module
public import Proofs.mahler_measure_lattice_reduction
public import Proofs.theta_frame_nonvanishing
public import Proofs.theta_series_nonvanishing_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

theorem sequence_property_from_2 {c : ℕ → ℝ} (h : lattice_reduction_property_height_discriminant_degree_bounds c) :
    positive_definite_integer_reduction_bound_gaussian_theta_transformations_2 := fun g => ⟨c g, h g⟩

theorem sequence_property_from {c : ℕ → ℝ} (h : positive_sequence_with_symplectic_property_height_discriminant_degree_bounds c) : symplectic_uniform_bound_property :=
  fun g => ⟨c g, h g⟩

theorem frame_nonvanishing_from_real_threshold {M₁ : ℕ → ℝ → ℕ}
    (h : frame_nonvanishing_property_height_discriminant_degree_bounds M₁) : existence_nonvanishing_frame_element_gaussian_theta_transformations_3 :=
  fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem divisibility_frame_nonvanishing_from_nat_sequence {L : ℕ → ℕ} (h : divisibility_frame_property L) :
    frame_nonvanishing_property_gaussian_theta_transformations_2 := fun g => ⟨L g, h g⟩

theorem spectral_decay_from_real_threshold {M₁ : ℕ → ℝ → ℕ} (h : spectral_decay_property M₁) :
    uniform_exponential_decay_bound := fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem closure_membership_from_nat_sequence {L : ℕ → ℕ} (h : closure_membership_property L) :
    closure_membership_from_nonvanishing := fun g => ⟨L g, h g⟩

theorem zero_locus_eigenvalue_span_from_nat_sequence {L : ℕ → ℕ} (h : zero_locus_membership_via_finite_set L) : zero_locus_covering_property :=
  fun g => ⟨L g, h g⟩

theorem character_variety_closure_from_nat_sequence {L : ℕ → ℕ} (h : closure_membership_via_finite_set L) :
    closure_membership_from_divisibility := fun g => ⟨L g, h g⟩

theorem zero_locus_to_character_variety_from_nat_sequence {L : ℕ → ℕ} (h : zero_locus_to_closure_membership L) :
    zero_locus_membership_condition_gaussian_theta_transformations := fun g => ⟨L g, h g⟩

theorem nat_seq_prop_implies_frame_property {L : ℕ → ℕ} (h : parametric_nullstellensatz_property L) :
    frame_nonvanishing_property_gaussian_theta_transformations_3 := fun g => ⟨L g, h g⟩

theorem real_seq_prop_implies_theta_bound {K : ℕ → ℝ → ℝ} (h : theta_series_bound_property K) :
    theta_summability_bound := fun g c hc => ⟨K g c, h g c hc⟩

theorem real_nat_seq_prop_implies_fourier_bound {N₀ : ℕ → ℝ → ℕ} (h : fourier_coefficient_bound_property N₀) :
    theta_decomposition_eventually := fun g c hc => ⟨N₀ g c, h g c hc⟩

theorem nat_seq_prop_implies_integer_fourier_bound {N₀ : ℕ → ℕ} (h : integer_fourier_bound_property N₀) :
    eventual_frame_membership_property := fun g => ⟨N₀ g, h g⟩

def capped_threshold_value (g : ℕ) : ℝ :=
  min (scaled_bound_from_C mahler_measure_bound_height_discriminant_degree_bounds g) (1 / 2)

def frame_nat_bound_a (g : ℕ) : ℕ :=
  2 * max (frame_bound_formula g (capped_threshold_value g)) 1

def frame_nat_bound_b (g : ℕ) : ℕ :=
  2 * max (theta_bound_formula g (capped_threshold_value g)) 1

def nat_bound_product (g : ℕ) : ℕ :=
  frame_nat_bound_a g * frame_nat_bound_b g

def ceiling_nat_bound (g : ℕ) : ℕ :=
  max (⌈2 * explicit_bound_function_height_discriminant_degree_bounds g (capped_threshold_value g)⌉₊ + 1) 1

theorem three_hypotheses_imply_opaque_relation_a (hH : mahler_measure_bound_conjecture) (hM : reduction_from_hypothesis)
    (hS : bounded_reduction_implication) : positive_sequence_with_symplectic_property_height_discriminant_degree_bounds capped_threshold_value :=
  hS _ symplectic_action_well_definedness_instance (hM _ hH) symplectic_imaginary_determinant_minimizer_gaussian_theta_transformations_3

theorem five_hypotheses_imply_opaque_relation_b (hH : mahler_measure_bound_conjecture)
    (hM : reduction_from_hypothesis) (hS : bounded_reduction_implication)
    (hR : frame_bound_concrete) (hF : divisibility_from_frame_bound) :
    divisibility_frame_property frame_nat_bound_a :=
  hF capped_threshold_value frame_bound_formula symplectic_action_well_definedness_instance
    (three_hypotheses_imply_opaque_relation_a hH hM hS) hR
    (main_symplectic_invariance_theorem symplectic_action_well_definedness_instance
      (theta_transform_main_implication_gaussian_theta_transformations_2 symplectic_action_well_definedness_instance theta_spanning_property_conclusion
        theta_span_submodule_main nonvanishing_of_period_matrix_gaussian_theta_transformations_3) main_theta_local_analyticity)

theorem five_hypotheses_imply_opaque_relation_c (hH : mahler_measure_bound_conjecture)
    (hM : reduction_from_hypothesis) (hS : bounded_reduction_implication) (hD : spectral_decay_concrete)
    (hC : affine_nullstellensatz_bound_exists) : closure_membership_property frame_nat_bound_b :=
  hC capped_threshold_value theta_bound_formula symplectic_action_well_definedness_instance (three_hypotheses_imply_opaque_relation_a hH hM hS)
    (theta_transform_main_implication_gaussian_theta_transformations_2 symplectic_action_well_definedness_instance theta_spanning_property_conclusion
      theta_span_submodule_main nonvanishing_of_period_matrix_gaussian_theta_transformations_3) main_theta_local_analyticity hD

theorem nine_hypotheses_imply_opaque_relation_d (h_poly_ideal : nonzero_polynomial_in_ideal) (hH : mahler_measure_bound_conjecture)
    (hM : reduction_from_hypothesis) (hS : bounded_reduction_implication)
    (hR : frame_bound_concrete) (hF : divisibility_from_frame_bound)
    (hD : spectral_decay_concrete) (hC : affine_nullstellensatz_bound_exists) (hI : product_degree_bound_property) :
    zero_locus_membership_via_finite_set nat_bound_product :=
  hI _ _ (primality_from_hypothesis main_theta_local_analyticity) h_poly_ideal
    (five_hypotheses_imply_opaque_relation_b hH hM hS hR hF) main_theta_local_analyticity
    (five_hypotheses_imply_opaque_relation_c hH hM hS hD hC) main_theorem_gaussian_theta_transformations_13
    zero_locus_density_property_instance
    (combined_geometry_main_result nonvanishing_locus_connected_gaussian_theta_transformations_3 bounded_holomorphic_extension_main)
    local_parametrization_property_result

theorem six_hypotheses_imply_opaque_relation_e (hH : mahler_measure_bound_conjecture) (hM : reduction_from_hypothesis)
    (hS : bounded_reduction_implication) (hK : explicit_bound_satisfies_theta_property)
    (hP : ceiling_of_K_gives_fourier_bound_height_discriminant_degree_bounds) (hT : max_of_N0_satisfies_integer_fourier_bound) :
    integer_fourier_bound_property ceiling_nat_bound :=
  hT capped_threshold_value _ symplectic_action_well_definedness_instance (three_hypotheses_imply_opaque_relation_a hH hM hS)
    (hP _ theta_spanning_property_conclusion theta_span_submodule_main theta_product_formula_main hK)
    main_result_3

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds
