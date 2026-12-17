module

public import Proofs.torsion_height_bounds_2
public import Proofs.diophantine_torsion_bounds
public import Proofs.height_one_spectrum_exists
public import Proofs.primitive_recursive_computability
public import Proofs.weierstrass_period_bound
public import Proofs.bounded_integer_polynomial_finiteness
public import Proofs.basel_sum_bounds
public import Proofs.height_embedding_bound
public import Proofs.height_discriminant_bound_2
public import Proofs.eisenstein_series_bound_3
public import Proofs.valuation_height_divisibility
public import Proofs.torsion_height_transfer
public import Proofs.j_invariant_height_bound_2
public import Proofs.valuation_coprime_vanishing
public import Proofs.weierstrass_height_bound
public import Proofs.abc_miyaoka_bound
public import Proofs.curve_discriminant_valuation
public import Proofs.weierstrass_torsion_galois_2
public import Proofs.coprime_curve_discriminant
public import Proofs.diophantine_fermat_bound

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds

theorem p_torsion_product_number_field_conclusion (hu : existence_of_period_pair_valuation_height_bounds_5_2) (hf : weierstrass_p_surjectivity_and_fiber_structure) (hs : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) :
    p_torsion_product_number_field_valuation_height_bounds_5_3 :=
  have hg := uniformization_from_finiteness_valuation_height_bounds_5_2 hf
  have hn := lattice_discriminant_from_finiteness_unconditional hf
  torsion_descent_via_structure weierstrass_point_map_commutes_valuation_height_bounds_5_3
    (algebraicity_implies_torsion_descent_result finite_galois_stable_set_is_algebraic_result) torsion_structure_theorem
    (main_theorem_implication_f_instance
      (main_theorem_implication_d hu (main_theorem_implication_c_placeholder hg hn lattice_quotient_by_torsion_point_unconditional)
        main_result_instance_valuation_height_bounds_5 hs)
      (trivial_main_theorem_implication hu hg hn main_namespace_instance_3))

theorem period_pair_implies_height_bound_composition (hu : existence_of_period_pair_valuation_height_bounds_5_2) (hf : weierstrass_p_surjectivity_and_fiber_structure)
    (hs : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) : height_bound_property_at_eighty :=
  have ht := p_torsion_product_number_field_conclusion hu hf hs
  have hb := main_implication_2_holds hu
    (main_theorem_implication_c_placeholder (uniformization_from_finiteness_valuation_height_bounds_5_2 hf) (lattice_discriminant_from_finiteness_unconditional hf)
      lattice_quotient_by_torsion_point_unconditional)
    (discriminant_bound_from_norm_sum sum_inv_norm_pow_le_25_diophantine_approximation_and_torsion_3) hs
  main_implication_5_diophantine_approximation_and_torsion_2 galois_representation_from_torsion_valuation_height_bounds_5_2 galois_correspondence_from_representation_valuation_height_bounds_5_3 ht
    galois_group_eigenvalue_or_contains_sl2 _
    (conclusion_from_conditions_diophantine_approximation_and_torsion_2
      (algebraic_canonical_subgroup_holds weierstrass_point_map_commutes_valuation_height_bounds_5_3 canonical_subgroup_independent_of_generator_valuation_height_bounds_5_2) weierstrass_abc_valuation_bound
      (complex_to_number_field_torsion_transfer weierstrass_point_map_commutes_valuation_height_bounds_5_3 _ hb)
      (main_implication_three_with_explicit_constants height_decomposition_main_result))
    (conclusion_from_conditions_diophantine_approximation_and_torsion_3
      (main_hypothesis_bundle_alias weierstrass_point_map_commutes_valuation_height_bounds_5_3 valuation_extension_galois_ramification_result main_theorem_valuation_height_bounds_5_3
        global_torsion_height_bound_valuation_height_bounds_5_2 ht)
      (valuation_divisibility_height_bound_diophantine_approximation_and_torsion_2 height_decomposition_main_result))

theorem diophantine_bound_implies_four_height_properties (hr : height_bound_property_at_eighty) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d, height_bound_with_error_term_valuation_height_bounds_5 d (1 / 3600) (A d 3599)) :
    height_bound_property_B (linear_transform_A A) ∧ height_bound_by_H (scaled_offset_computation A) ∧
      algebraic_bound_by_c (bound_27_pow_composed_with_scaled_offset A) ∧
      cardinality_bound_by_m (bound_odd_pow_composed A) :=
  have hb := height_bound_implication_six_proof hr scalar_matrix_height_decomposition_bound A hA
  have hh := abc_implies_miyaoka_diophantine_approximation_and_torsion_3 A hb
  have he := conclusion_from_H (szpiro_implies_height_bound_diophantine_approximation_and_torsion_2 height_decomposition_main_result) hh
  ⟨hb, hh, he, conclusion_from_c finite_solution_set_bound_conclusion he⟩

theorem opaque_implication_3 (hu : existence_of_period_pair_valuation_height_bounds_5_2) (hf : weierstrass_p_surjectivity_and_fiber_structure) (hs : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2)
    (hz : epsilon_bound_derivation) (hl : local_bound_inequality) (hp : global_height_bounds) (hj : degenerate_curve_height_bound) :
    four_transformations_hold_diophantine_approximation_and_torsion_3 := fun A hA =>
  diophantine_bound_implies_four_height_properties (period_pair_implies_height_bound_composition hu hf hs) A
    (conclusion_bound_diophantine_approximation_and_torsion_2 hz hl hp hj hA)

theorem four_transformations_imply_discriminant_bound (h : four_transformations_hold_diophantine_approximation_and_torsion_3) : discriminant_and_bound_hold_diophantine_approximation_and_torsion_3 :=
  fun A hA =>
    have hs := coprime_vanishing_implies_exponential_bound_unconditional
      (valuation_bound_implies_coprime_vanishing_diophantine_approximation_and_torsion_2 main_result_57) _ (h A hA).1
    ⟨hs, exponential_bound_implies_fermat_result _ hs⟩

theorem opaque_implication (hu : existence_of_period_pair_valuation_height_bounds_5_2) (hf : weierstrass_p_surjectivity_and_fiber_structure)
    (hs : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) (hz : epsilon_bound_derivation) (hl : local_bound_inequality) (hp : global_height_bounds)
    (hj : degenerate_curve_height_bound) : discriminant_and_bound_hold_diophantine_approximation_and_torsion_3 :=
  four_transformations_imply_discriminant_bound (opaque_implication_3 hu hf hs hz hl hp hj)

theorem opaque_implication_4 (hu : existence_of_period_pair_valuation_height_bounds_5_2) (hf : weierstrass_p_surjectivity_and_fiber_structure)
    (hs : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) (hi : abc_inequality_implies_abc_variant) (hh : abc_implies_hall_with_radical) (hm : bounded_sixth_power_divisor)
    (hg : hall_implies_curve_bound_valuation_height_bounds_5_2) : sequence_property_implies_bound_diophantine_approximation_and_torsion_3 := fun K hK =>
  approximation_implies_fermat_shift_diophantine_approximation_and_torsion_2 height_log_bound_for_rationals_valuation_height_bounds_5_2 (period_pair_implies_height_bound_composition hu hf hs) (K 82)
    (K_n_at_least_one hK 82) (conclusion_bound_diophantine_approximation_and_torsion_3 hi hh hm hg hK)

end valuation_height_bounds_4.diophantine_approximation_and_torsion
