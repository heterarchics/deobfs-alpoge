module
public import Proofs.transcendence_degree_sieve
public import Proofs.inversion_rational_distance
public import Proofs.quadratic_field_height_bounds
public import Proofs.height_lower_bound
public import Proofs.encoding_polynomial_coefficients
public import Proofs.combined_decomposition
public import Proofs.squarefree_quadratic_extension
public import Proofs.valuation_subring_kahler
public import Proofs.transcendental_independence
public import Proofs.integral_transcendental

public section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open valuation_height_bounds_3.mordell_heights_and_laurent_derivatives valuation_height_bounds_3.heights_valuations_kahler valuation_height_bounds_3.matrix_filtration_data bounded_height_framework.V.algebraic_independence_bounding

theorem growth_condition_on_G : growth_condition_point_existence :=
  main_hypothesis_conjunction_quadratic_field_height_bounds_2 main_theorem_good_point_existence height_lower_bound_main

theorem zero_set_bound_implies_degree6_root_bound (G : ℕ → ℕ) (h : zero_set_cardinality_bound_heights_valuations_kahler G) : squarefree_degree6_root_bound (G 7) :=
  collatz_from_degree6_holds open_immersion_integral_property_quadratic_field_height_bounds
    (main_implication_chain_result_quadratic_field_height_bounds integral_closure_valuation_3.integral_basis_existence_holds_heights_valuations_kahler basis_properties_conjecture_holds squarefree_degree2_hyp_prop_main
      degree6_hyp_prop_holds) G h

theorem euclidean_plane_large_set_collinear_or_cospherical.opaque_sum_property {N B : ℕ} (h : euclidean_plane_large_set_collinear_or_cospherical N)
    (hB : squarefree_degree6_root_bound B) : collinear_or_cospherical_decomposition (N + (B + 8) + 4) :=
  combined_decomposition_main_result N (B + 8) h (uniform_cospherical_extraction_main (B + 1)
    (complex_bound_implies_collinear_quadratic_field_height_bounds_3 B (squarefree_implies_complex_bound_holds B hB)))

theorem opaque_existence_of_witness (hP : auxiliary_polynomial_height_bound_height_bounds_special_sets linear_bound_t_over_d_plus_c) (hH : bounded_rational_points_squarefree)
    (hU : bounded_valuation_count_by_degree) : ∃ N, collinear_or_cospherical_decomposition N := by
  obtain ⟨N, hN⟩ := (main_theorem_decomposition_and_boundedness hP hH hU).1
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  exact ⟨_, euclidean_plane_large_set_collinear_or_cospherical.opaque_sum_property (N := N) hN
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq⟩

theorem monotone_G_dual_geometric_properties {G : ℕ → ℕ} (hG : Monotone G) (hF : degree_constrained_height_bound G)
    (hD : fiber_count_bound_heights_valuations_kahler G) (hP : zero_set_cardinality_bound_heights_valuations_kahler G) :
    euclidean_plane_large_set_collinear_or_cospherical (composed_bound_via_G G) ∧ bounded_points_no_3collinear_no_4cospherical (composed_bound_via_G G + 7) :=
  sieve_structure_instance.monotone_G_dual_geometric_properties growth_condition_on_G zero_set_bound_implies_degree6_root_bound hG hF hD hP

theorem lift_G_dual_properties {G G' : ℕ → ℕ} (hL : Lift G G') (hF : degree_constrained_height_bound G)
    (hD : fiber_count_bound_heights_valuations_kahler G) (hP : zero_set_cardinality_bound_heights_valuations_kahler G) :
    collinear_cospherical_decomposition.euclidean_plane_large_set_collinear_or_cospherical (G' 0) ∧ collinear_cospherical_decomposition.bounded_points_no_3collinear_no_4cospherical (G' 0) :=
  sieve_structure_instance.lift_G_dual_properties growth_condition_on_G zero_set_bound_implies_degree6_root_bound hL hF hD hP

theorem ramsey_graham_conjecture_statement_holds : collinear_cospherical_decomposition.lift_implies_all_bounds :=
  sieve_structure_instance.main_theorem_32 growth_condition_on_G zero_set_bound_implies_degree6_root_bound

theorem opaque_sum_property {G G' : ℕ → ℕ} (hL : Lift G G') (hF : degree_constrained_height_bound G)
    (hD : fiber_count_bound_heights_valuations_kahler G) (hP : zero_set_cardinality_bound_heights_valuations_kahler G) : collinear_or_cospherical_decomposition (G' 0) := by
  have key := (monotone_G_dual_geometric_properties hL.1.1 hF hD hP).1.opaque_sum_property (zero_set_bound_implies_degree6_root_bound G hP)
  have h₁ := iterate_lower_bound_quadratic_field_height_bounds hL.1
  have h₂ := (hL.1.up (hL.1.norm_add_le_of_le_padic_norm_bounds_and_embeddings h₁ h₁) (by norm_num)).trans (hL.2 0)
  have h₃ : G 7 + 2 ≤ composed_bound_via_G G := by
    rw [composed_bound_via_G, auxiliary_complexity_bound]
    omega
  intro S hS hlt
  exact key S hS (lt_of_le_of_lt (by exact_mod_cast (by omega)) hlt)

end valuation_height_bounds_3.quadratic_field_height_bounds
