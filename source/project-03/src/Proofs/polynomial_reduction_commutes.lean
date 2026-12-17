module
public import Proofs.core_height_valuation
public import Proofs.lift_vanishing_valuation
public import Proofs.hensel_implicit_root
public import Proofs.regular_lift_coord_map

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K]
  [CharP K p] [CommRing A] [Algebra (witt_vector_length_two p k) A] {σ : hyperbolic_graph_data} {x : σ.constraint_type_map_ring_hom_group → witt_vector_length_two p k}
  {M : perfect_ring_data p k K A} {z : A}

namespace hyperbolic_graph_data

abbrev reduce_polynomial_coefficients {ι : Type} (x : ι → witt_vector_length_two p k) : ι → k := fun l => witt_coeff_zero_ring_hom (x l)

def evaluated_polynomial_element (x : σ.constraint_type_map_ring_hom_group → witt_vector_length_two p k) (u z : A) (a : σ.Γ × Fin 3) : A :=
  aevalAeval u z (num_poly_base x (σ.s a.1 a.2))

structure good_triple_structure (x : σ.constraint_type_map_ring_hom_group → witt_vector_length_two p k) (M : perfect_ring_data p k K A) (z : A) : Prop where
  core : Core x
  aeval_eq_zero : aevalAeval M.coord z (eqn_poly_base x) = 0
  core_implies_main_property_map_ring_hom_group : evaluation_consistency_structure (reduce_polynomial_coefficients x) M.pair_def (M.red z)

omit [IsAlgClosed k] in
theorem reduce_commutes_with_map_ring_hom_group_2 (x : σ.constraint_type_map_ring_hom_group → witt_vector_length_two p k) (c : σ.Γ) :
    restrict_witt_vector_polynomial (eqn_poly x c) = eqn_poly (reduce_polynomial_coefficients x) c := (poly_c_map_ring_hom witt_coeff_zero_ring_hom x c).symm

omit [IsAlgClosed k] in
theorem reduce_commutes_with_map_ring_hom_group_3 (x : σ.constraint_type_map_ring_hom_group → witt_vector_length_two p k) (c : σ.Γ) (s : σ.poly_degree_bound_structure) :
    restrict_witt_vector_polynomial (num_poly x c s) = num_poly (reduce_polynomial_coefficients x) c s := (poly_cs_map_ring_hom witt_coeff_zero_ring_hom x c s).symm

omit [IsAlgClosed k] [CharP K p] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem red_evaluated_element_eq (c : σ.Γ) (j : Fin 3) :
    M.red (evaluated_polynomial_element x M.coord z (c, j)) =
      aevalAeval M.pair_def (M.red z) (num_poly_base (reduce_polynomial_coefficients x) (σ.s c j)) := by
  rw [evaluated_polynomial_element, M.red_commutes_with_two_var_poly_eval, reduce_commutes_with_map_ring_hom_group_3]

omit [IsAlgClosed k] [CharP K p] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem red_sum_eval_eq (c : σ.Γ) :
    M.red (aevalAeval M.coord z (σ.aux_poly (eqn_poly x) (num_poly_base x) c)) =
      aevalAeval M.pair_def (M.red z) (σ.aux_poly (eqn_poly (reduce_polynomial_coefficients x)) (num_poly_base (reduce_polynomial_coefficients x)) c) := by
  have e1 : (fun c => (eqn_poly x c).map (mapRingHom witt_coeff_zero_ring_hom)) = eqn_poly (reduce_polynomial_coefficients x) :=
    funext fun c => (poly_c_map_ring_hom witt_coeff_zero_ring_hom x c).symm
  have e2 : (fun s => (num_poly_base x s).map (mapRingHom witt_coeff_zero_ring_hom)) = num_poly_base (reduce_polynomial_coefficients x) :=
    funext fun s => (poly_cs_map_ring_hom witt_coeff_zero_ring_hom x σ.base_point_of_sigma s).symm
  rw [M.red_commutes_with_two_var_poly_eval, restrict_witt_vector_polynomial, ← map_ring_hom_map_ring_hom_group_3, e1, e2]

private theorem comm_ring_product_rearrangement {R : Type} [CommRing R] {e s n n₀ u g t : R} (he : e = n * t)
    (hs : s = n₀ * t) (hu : n₀ * u = g) : e * g = n * u * s := by
  rw [he, hs, ← hu]
  ring

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem Core.core_implies_good_triple_exists (h : Core x) {ξ υ : K} (hA : evaluation_consistency_structure (reduce_polynomial_coefficients x) ξ υ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (witt_vector_length_two p k) A) (M : perfect_ring_data p k K A) (z : A),
      M.pair_def = ξ ∧ M.red z = υ ∧ good_triple_structure x M z := by
  obtain ⟨intertwining_structured_decomposition_partition_3, -, hy⟩ := hA.toextended_polynomial_valuation_conditions.core_evaluation_step.consequences_map_ring_hom_group
  have e := reduce_commutes_with_map_ring_hom_group_2 x σ.base_point_of_sigma
  obtain ⟨A, _, _, M, z, hb, hz, h0⟩ := hensel_complete_discrete_valuation (G := eqn_poly_base x) (x := ξ) (y := υ)
    (by rw [e]; exact intertwining_structured_decomposition_partition_3.aeval_eq_zero) (by rw [e]; exact hy)
  refine ⟨A, inferInstance, inferInstance, M, z, hb, hz, h, h0, ?_⟩
  rw [hb, hz]
  exact hA

namespace good_triple_structure

variable (h : good_triple_structure x M z)
include h

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem coordinate_field_transcendental_separable : dual_separation_condition k M.pair_def :=
  h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step.consequences_map_ring_hom_group.2.1

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem coord_zero_nonzero_mod_red (c : σ.Γ) : M.red (evaluated_polynomial_element x M.coord z (c, 0)) ≠ 0 := by
  rw [red_evaluated_element_eq]
  intro e
  apply h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step.ne_zero c
  simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power, e, zero_div]

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem coord_zero_is_unit (c : σ.Γ) : IsUnit (evaluated_polynomial_element x M.coord z (c, 0)) :=
  M.red_nonzero_is_unit _ (h.coord_zero_nonzero_mod_red c)

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem aeval_of_polynomial_is_unit (c : σ.Γ) :
    IsUnit (aevalAeval M.coord z (σ.aux_poly (eqn_poly x) (num_poly_base x) c)) := by
  refine M.red_nonzero_is_unit _ ?_
  rw [red_sum_eval_eq]
  intro e
  apply (h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.adjoin_subalgebra c).resultant_nonzero_linear_recurrence_and_polynomial_bounds
  rw [← h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step.eval_degree_four_identity c, specialized_aeval_ratio, aeval_ratio_derivative_power, map_mul, e, mul_zero, zero_div]

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem coordinate_ratio_identity (c : σ.Γ) (j : Fin 3) :
    evaluated_polynomial_element x M.coord z (c, j) * Ring.inverse (evaluated_polynomial_element x M.coord z (c, 0)) *
      aevalAeval M.coord z (num_poly_base x (σ.s c 0)) = aevalAeval M.coord z (num_poly_base x (σ.s c j)) := by
  rw [mul_assoc, show aevalAeval M.coord z (num_poly_base x (σ.s c 0)) = evaluated_polynomial_element x M.coord z (c, 0) from rfl,
    Ring.inverse_mul_cancel _ (h.coord_zero_is_unit c), mul_one]
  rfl

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem reduced_coordinate_ratio_formula (c : σ.Γ) (j : Fin 3) :
    M.red (evaluated_polynomial_element x M.coord z (c, j) * Ring.inverse (evaluated_polynomial_element x M.coord z (c, 0))) =
      σ.triple_section_aeval_ratio M.pair_def (M.red z) (eqn_poly (reduce_polynomial_coefficients x)) (num_poly_base (reduce_polynomial_coefficients x)) c j /
        σ.triple_section_aeval_ratio M.pair_def (M.red z) (eqn_poly (reduce_polynomial_coefficients x)) (num_poly_base (reduce_polynomial_coefficients x)) c 0 := by
  have hy := h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step.consequences_map_ring_hom_group.2.2
  rw [map_mul, M.red_preserves_ring_inverse, red_evaluated_element_eq, red_evaluated_element_eq, ← div_eq_mul_inv]
  simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

def adjoin_subalgebra (h : good_triple_structure x M z) (c : σ.Γ) : witness_data_linear_recurrence_and_polynomial_bounds M (evaluated_polynomial_element x M.coord z) where
  x := evaluated_polynomial_element x M.coord z (c, 1) * Ring.inverse (evaluated_polynomial_element x M.coord z (c, 0))
  y := evaluated_polynomial_element x M.coord z (c, 2) * Ring.inverse (evaluated_polynomial_element x M.coord z (c, 0))
  s := evaluated_polynomial_element x M.coord z (c, 0)
  G := eqn_poly x c
  Q a := num_poly x c (σ.s a.1 a.2) * unit_poly_map_ring_hom_group x c
  N := 4 * σ.degree_param_map_ring_hom_group + 1
  monic := poly_c_is_monic x c
  aeval_eq_zero := (h.core.core_main_result_map_ring_hom_group h.aeval_eq_zero (h.coordinate_ratio_identity c 1) (h.coordinate_ratio_identity c 2)
    (h.coord_zero_is_unit c) (h.aeval_of_polynomial_is_unit c)).1
  basis_element_in_first_component := Submodule.subset_span ⟨(c, 0), rfl⟩
  xs_in_span := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.coord_zero_is_unit c), mul_one]
    exact Submodule.subset_span ⟨(c, 1), rfl⟩
  red_s_ne_zero := h.coord_zero_nonzero_mod_red c
  aeval_derivative_power_identity := by
    obtain ⟨-, -, hU, κ, -, hκ⟩ := h.core.core_main_result_map_ring_hom_group h.aeval_eq_zero (h.coordinate_ratio_identity c 1)
      (h.coordinate_ratio_identity c 2) (h.coord_zero_is_unit c) (h.aeval_of_polynomial_is_unit c)
    intro a
    have ha := hκ (σ.s a.1 a.2)
    have hs := hκ (σ.s c 0)
    rw [σ.weight_eq_four] at ha hs
    rw [map_mul]
    exact comm_ring_product_rearrangement ha hs hU
  adjoin_conjugate_ranges_is_top := by
    rw [h.reduced_coordinate_ratio_formula c 1, h.reduced_coordinate_ratio_formula c 2]
    exact (h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step.half_module c).adjoin_conjugate_ranges_is_top
  coordinate_field_transcendental_separable := by
    rw [h.reduced_coordinate_ratio_formula c 1]
    exact h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step.coordinate_field_transcendental_separable c

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem constructed_G_equals_polynomial (c : σ.Γ) : (h.adjoin_subalgebra c).G = eqn_poly x c := rfl

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem reduced_x_coordinate_formula (c : σ.Γ) : M.red (h.adjoin_subalgebra c).x =
    σ.eval_at_gamma M.pair_def (M.red z) (eqn_poly (reduce_polynomial_coefficients x)) (num_poly_base (reduce_polynomial_coefficients x)) c :=
  h.reduced_coordinate_ratio_formula c 1

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem reduced_y_coordinate_formula (c : σ.Γ) : M.red (h.adjoin_subalgebra c).y =
    σ.eval2_at_gamma M.pair_def (M.red z) (eqn_poly (reduce_polynomial_coefficients x)) (num_poly_base (reduce_polynomial_coefficients x)) c :=
  h.reduced_coordinate_ratio_formula c 2

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem base_case_coordinates : (h.adjoin_subalgebra σ.base_point_of_sigma).x = M.coord ∧ (h.adjoin_subalgebra σ.base_point_of_sigma).y = z := by
  have ev : ∀ {B B' : (witt_vector_length_two p k)[X][Y]}, eqn_poly_base x ∣ B - B' →
      aevalAeval M.coord z B = aevalAeval M.coord z B' := fun ⟨r, hr⟩ => by
    rw [← sub_eq_zero, ← map_sub, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have hu := h.coord_zero_is_unit σ.base_point_of_sigma
  have e1 := ev h.core.mapped_w_divisibility
  have e2 := ev h.core.scale_by_five_modulus
  rw [map_mul, aevalAeval_C, aeval_X] at e1
  rw [map_mul, aevalAeval_Y] at e2
  constructor
  · show aevalAeval M.coord z (num_poly_base x (σ.s σ.base_point_of_sigma 1)) *
      Ring.inverse (aevalAeval M.coord z (num_poly_base x (σ.s σ.base_point_of_sigma 0))) = M.coord
    rw [e1, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (num_poly_base x (σ.s σ.base_point_of_sigma 0))) hu, mul_one]
  · show aevalAeval M.coord z (num_poly_base x (σ.s σ.base_point_of_sigma 2)) *
      Ring.inverse (aevalAeval M.coord z (num_poly_base x (σ.s σ.base_point_of_sigma 0))) = z
    rw [e2, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (num_poly_base x (σ.s σ.base_point_of_sigma 0))) hu, mul_one]

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem membership_equivalence_red_aeval_commute_group (c : σ.Γ) (P : place_type_measure_minkowski_constructions k K) : (h.adjoin_subalgebra c).good_function_structure_probabilistic_independence_bounds P ↔
    σ.is_special_point_at_galois_element M.pair_def (M.red z) (eqn_poly (reduce_polynomial_coefficients x)) (num_poly_base (reduce_polynomial_coefficients x)) c P := by
  rw [witness_data_linear_recurrence_and_polynomial_bounds.good_function_structure_probabilistic_independence_bounds, h.reduced_x_coordinate_formula, h.reduced_y_coordinate_formula, h.constructed_G_equals_polynomial, reduce_commutes_with_map_ring_hom_group_2]

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem evaluation_of_sl2_at_point (c : σ.Γ) : ∃ κ : A, IsUnit κ ∧ ∀ s, aevalAeval M.coord z (num_poly_base x s) =
    aevalAeval (h.adjoin_subalgebra c).x (h.adjoin_subalgebra c).y (num_poly x c s) * κ ^ σ.wt s := by
  obtain ⟨-, -, -, κ, hκ, boolean_component_weight⟩ := h.core.core_main_result_map_ring_hom_group h.aeval_eq_zero (h.coordinate_ratio_identity c 1)
    (h.coordinate_ratio_identity c 2) (h.coord_zero_is_unit c) (h.aeval_of_polynomial_is_unit c)
  exact ⟨κ, hκ, boolean_component_weight⟩

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem cross_coordinate_recurrence (c c' : σ.Γ) :
    (h.adjoin_subalgebra c').x * aevalAeval (h.adjoin_subalgebra c).x (h.adjoin_subalgebra c).y (num_poly x c (σ.s c' 0)) =
      aevalAeval (h.adjoin_subalgebra c).x (h.adjoin_subalgebra c).y (num_poly x c (σ.s c' 1)) := by
  obtain ⟨κ, hκ, boolean_component_weight⟩ := h.evaluation_of_sl2_at_point c
  have h0 := boolean_component_weight (σ.s c' 0)
  have h1 := boolean_component_weight (σ.s c' 1)
  rw [σ.weight_eq_four] at h0 h1
  refine (hκ.pow 4).mul_right_cancel ?_
  rw [mul_assoc, ← h0, ← h1]
  exact h.coordinate_ratio_identity c' 1

omit [CharP K p] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem almost_every_nonempty (P : place_type_measure_minkowski_constructions k K) : ∃ c, (h.adjoin_subalgebra c).good_function_structure_probabilistic_independence_bounds P := by
  rcases h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.cover P with hP | hP
  · exact ⟨_, (h.membership_equivalence_red_aeval_commute_group _ P).2 hP⟩
  · exact ⟨_, (h.membership_equivalence_red_aeval_commute_group _ P).2 hP⟩

theorem membership_in_span (P : place_type_measure_minkowski_constructions k K) : M.exponential_value_achieved (evaluated_polynomial_element x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.almost_every_nonempty P
  exact hc.membership_in_span h.coordinate_field_transcendental_separable

theorem regular_lift_exists : Nonempty (regular_lift_structure M (evaluated_polynomial_element x M.coord z)) :=
  bounded_height_framework.linear_recurrence_and_polynomial_bounds.regular_lift_exists fun P => by
    obtain ⟨c, hc⟩ := h.almost_every_nonempty P
    exact hc.lift_implies_vanishing_condition

end good_triple_structure

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
