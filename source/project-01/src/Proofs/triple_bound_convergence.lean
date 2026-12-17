module
public import Proofs.theta_uniform_bounds
public import Proofs.symmetric_matrix_differentiability
public import Proofs.quadratic_form_bounds_4
public import Proofs.quadratic_form_bounds
public import Proofs.primitive_element_separability
public import Proofs.gaussian_theta_nullstellensatz
public import Proofs.implicit_function_roots
public import Proofs.nonvanishing_locus_connected
public import Proofs.entire_growth_polynomial
public import Proofs.mv_poly_smoothness_2
public import Proofs.symplectic_block_relations
public import Proofs.theta_transform_conjecture
public import Proofs.gaussian_theta_summability_9

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

private lemma composite_bound_positive {L B B' : ℕ → ℕ} {g : ℕ} (h : 0 < L g) :
    0 < composite_bound_formula_height_discriminant_degree_bounds L B B' g := by
  unfold composite_bound_formula_height_discriminant_degree_bounds
  positivity

theorem triple_bound_convergence_main : triple_bound_convergence := by
  intro morphism_evaluation_at_points hC hI h_gaussian_implies L B B' c hL hc hB hB' g
  refine ⟨composite_bound_positive (hL g).1, fun M hM hdvd => ?_⟩
  have hL' : L g ∣ M :=
    ((dvd_mul_right (L g) (2 * max (B g) 1)).trans (dvd_mul_right _ _)).trans hdvd
  have h2 : 2 * max (B g) 1 ∣ M :=
    ((dvd_mul_left (2 * max (B g) 1) (L g)).trans (dvd_mul_right _ _)).trans hdvd
  have h4 : 4 * max (B' g) 1 ∣ M := (dvd_mul_left _ _).trans hdvd
  exact hI (smoothness_implies_primality_instance main_theorem_gaussian_theta_transformations_7) h_gaussian_implies
    main_theta_local_analyticity main_theorem_gaussian_theta_transformations_7 main_theorem_gaussian_theta_transformations_13
    zero_locus_density_property_instance
    (combined_geometry_main_result nonvanishing_locus_connected_gaussian_theta_transformations_3 bounded_holomorphic_extension_main)
    local_parametrization_property_result g M hM ((hL g).2 M hM hL')
    (morphism_evaluation_at_points symplectic_action_well_definedness_instance theta_transform_conjecture_holds main_theorem_gaussian_theta_transformations_7 g
      (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM h2)
    (hC symplectic_action_well_definedness_instance theta_transform_conjecture_holds main_theorem_gaussian_theta_transformations_7
      level_two_nonvanishing_holds g (c g) (B' g) (hc g).1 (hc g).2 (hB' g) M hM h4)

end bounded_height_framework_2.gaussian_theta_transformations
