module
public import Proofs.witt_ring_truncation
public import Proofs.valuation_bound_polynomial
public import Proofs.pushforward_composition
public import Proofs.good_pair_wronskian

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def pair_data_linear_recurrence_and_polynomial_bounds.map_presentation (P : pair_data_linear_recurrence_and_polynomial_bounds A) (b : coefficient_data s A) (c : s.σ.Γ) (e : ℕ) {T : Type} [CommRing T]
    (g : A →+* witt_vector_length_two p T) : data_structure_linear_recurrence_and_polynomial_bounds_3 p T where
  G := (b.eqn_poly c).map (mapRingHom g)
  num := P.num.map (mapRingHom g)
  den := P.den.map (mapRingHom g)
  n := P.n.map (witt_coeff_zero_ring_hom.comp g)
  m := (P.def_pushforward_compose_group ^ e).map (witt_coeff_zero_ring_hom.comp g)
  a := P.a.map (witt_coeff_zero_ring_hom.comp g)
  U := P.bivariate_poly.map (mapRingHom (witt_coeff_zero_ring_hom.comp g))

def pair_data_linear_recurrence_and_polynomial_bounds.auxiliary_polynomial_linear_recurrence_and_polynomial_bounds (P : pair_data_linear_recurrence_and_polynomial_bounds A) (b : coefficient_data s A) (c : s.σ.Γ) (i j : fiber_index_type s.σ.g) (m r : ℕ) :
    A[X][Y] :=
  (b.num_poly c (s.basis i) %ₘ b.eqn_poly c) ^ m * (b.num_poly c (s.basis j) %ₘ b.eqn_poly c) * P.poly_ring_2 ^ r

variable {b : coefficient_data s A} {P : pair_data_linear_recurrence_and_polynomial_bounds A} {c c' : s.σ.Γ} {e : ℕ} {x : witt_vector_ring_hom p A}

private theorem map_compose_eval (x : witt_vector_ring_hom p A) (Q : A[X][Y]) :
    restrict_witt_vector_polynomial (Q.map (mapRingHom x.wit_ring_trunc_comp)) = Q.map (mapRingHom x.reduce_element) := by
  rw [restrict_witt_vector_polynomial, Polynomial.map_map, mapRingHom_comp, x.wit_ring_trunc_comp_eq]

namespace core_data_structure

variable (C : core_data_structure b x) (c : s.σ.Γ)

private theorem red_x_component : C.M.red (C.good_triple.adjoin_subalgebra c).x = (b.pair_data_map x.reduce_element).group_element_eval C.to_multilinear_map c := by
  rw [C.good_triple.reduced_x_coordinate_formula, core_data_structure.core_of_trunc_eq_core_of_full_2, C.shift_base_is_origin, C.prime_indexed_map_coincides]

private theorem red_y_component : C.M.red (C.good_triple.adjoin_subalgebra c).y = (b.pair_data_map x.reduce_element).second_group_element_eval C.to_multilinear_map c := by
  rw [C.good_triple.reduced_y_coordinate_formula, core_data_structure.core_of_trunc_eq_core_of_full_2, C.shift_base_is_origin, C.prime_indexed_map_coincides]

private theorem red_G_component : restrict_witt_vector_polynomial (C.good_triple.adjoin_subalgebra c).G = (b.pair_data_map x.reduce_element).eqn_poly c := by
  rw [C.good_triple.constructed_G_equals_polynomial, hyperbolic_graph_data.reduce_commutes_with_map_ring_hom_group_2, core_data_structure.core_of_trunc_eq_core_of_full_2]

end core_data_structure

private theorem core_data_structure.unit_evaluation_linear_recurrence_and_polynomial_bounds (C : core_data_structure b x) (c c' : s.σ.Γ) :
    IsUnit (aevalAeval (C.good_triple.adjoin_subalgebra c).x (C.good_triple.adjoin_subalgebra c).y ((b.pair_data_map x.wit_ring_trunc_comp).num_poly c (s.σ.s c' 0))) := by
  obtain ⟨κ, -, boolean_component_weight⟩ := C.good_triple.evaluation_of_sl2_at_point c
  have hu := C.good_triple.coord_zero_is_unit c'
  rw [show hyperbolic_graph_data.evaluated_polynomial_element (b.pair_data_map x.wit_ring_trunc_comp).core C.M.coord C.z (c', 0) =
    aevalAeval C.M.coord C.z (hyperbolic_graph_data.num_poly_base (b.pair_data_map x.wit_ring_trunc_comp).core (s.σ.s c' 0)) from rfl, boolean_component_weight] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem pair_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.projected_relation_preservation (h : P.validity_conditions_ring_homomorphism_compatibility b c c' e) (he : 0 < e) (C : core_data_structure b x) :
    (P.map_presentation b c e x.wit_ring_trunc_comp).triple_lattice_condition (C.good_triple.adjoin_subalgebra c) (C.good_triple.adjoin_subalgebra c') := by
  have hn : (P.map_presentation b c e x.wit_ring_trunc_comp).n = (P.pair_data_map x.reduce_element).n := by
    show P.n.map (witt_coeff_zero_ring_hom.comp x.wit_ring_trunc_comp) = P.n.map x.reduce_element
    rw [x.wit_ring_trunc_comp_eq]
  have hr := h.map x.reduce_element
  refine ⟨(coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2 b _ c).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.red_x_component, C.red_y_component, C.red_G_component]
    exact (b.pair_data_map x.reduce_element).root_multiplicity_condition_ring_homomorphism_compatibility C.to_multilinear_map c
  · set u := (C.good_triple.adjoin_subalgebra c).x
    set v := (C.good_triple.adjoin_subalgebra c).y
    obtain ⟨q, hq⟩ := (h.map x.wit_ring_trunc_comp).fraction
    have hz : aevalAeval u v ((b.pair_data_map x.wit_ring_trunc_comp).eqn_poly c) = 0 := (C.good_triple.adjoin_subalgebra c).aeval_eq_zero
    have e1 := congrArg (aevalAeval u v) hq
    rw [map_mul, hz, zero_mul, map_sub, map_mul, map_mul, sub_eq_zero] at e1
    have hx := C.good_triple.cross_coordinate_recurrence c c'
    refine (C.unit_evaluation_linear_recurrence_and_polynomial_bounds c c').mul_left_cancel ?_
    show _ * (_ * aevalAeval u v (P.pair_data_map x.wit_ring_trunc_comp).den) = _ * aevalAeval u v (P.pair_data_map x.wit_ring_trunc_comp).num
    rw [← e1, ← mul_assoc, mul_comm (aevalAeval u v _) (C.good_triple.adjoin_subalgebra c').x]
    exact congrArg (· * _) hx
  · exact (h.discriminant_of_polynomial.G_c_monic_and_degree_properties.pow e).map _
  · rw [hn]
    exact hr.nonzero.ne_zero_of_equiv
  · simpa [pair_data_linear_recurrence_and_polynomial_bounds.map_presentation] using Polynomial.map_dvd (witt_coeff_zero_ring_hom.comp x.wit_ring_trunc_comp) h.bezout_identity_for_norm_derivative
  · intro Q hQx h_intro_43
    rw [C.red_x_component] at hQx h_intro_43
    rw [hn] at h_intro_43
    unfold witness_data_linear_recurrence_and_polynomial_bounds.good_function_structure_probabilistic_independence_bounds
    rw [C.red_x_component, C.red_y_component, C.red_G_component]
    exact hr.valuation_leading_coeff_implies_witt_vector C.to_multilinear_map hQx h_intro_43
  · intro Q hQ
    rw [C.red_x_component, hn] at hQ
    unfold witness_data_linear_recurrence_and_polynomial_bounds.good_function_structure_probabilistic_independence_bounds
    rw [C.red_x_component, C.red_y_component, C.red_G_component]
    exact hr.negation_implies_witt_vector_B C.to_multilinear_map he hQ
  · rw [C.red_x_component, C.red_y_component]
    obtain ⟨q, hq⟩ := hr.wronskian
    have hz := ((b.pair_data_map x.reduce_element).root_multiplicity_condition_ring_homomorphism_compatibility C.to_multilinear_map c).aeval_eq_zero
    have e1 := congrArg (aevalAeval ((b.pair_data_map x.reduce_element).group_element_eval C.to_multilinear_map c)
      ((b.pair_data_map x.reduce_element).second_group_element_eval C.to_multilinear_map c)) hq
    simp only [map_sub, map_mul, hz, zero_mul, sub_eq_zero, aevalAeval_C] at e1
    dsimp only [pair_data_linear_recurrence_and_polynomial_bounds.map_presentation]
    rw [map_compose_eval, map_compose_eval, map_compose_eval, x.wit_ring_trunc_comp_eq,
      ← coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2]
    rw [pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group] at e1
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, Polynomial.map_pow, map_mul, aevalAeval_C] using e1

private theorem field_power_identity_linear_recurrence_and_polynomial_bounds {K : Type} [Field K] {pointwise_sum_lift sj upper_triangular_forces_zero_column excluded_index d gy u iterate_99 : K} {wi composed_polynomial_evaluation m r k : ℕ}
    (hd : d ≠ 0) (ha : upper_triangular_forces_zero_column * d ^ wi = pointwise_sum_lift * gy ^ (wi * k)) (hb : excluded_index * d ^ composed_polynomial_evaluation = sj * gy ^ (composed_polynomial_evaluation * k))
    (every_mv_polynomial_is_bounded : gy ^ k * u = iterate_99) (hm : wi * m + composed_polynomial_evaluation = r) :
    pointwise_sum_lift ^ m * sj / d ^ r * iterate_99 ^ r = upper_triangular_forces_zero_column ^ m * excluded_index * u ^ r := by
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hd), ← every_mv_polynomial_is_bounded]
  calc pointwise_sum_lift ^ m * sj * (gy ^ k * u) ^ r = (pointwise_sum_lift * gy ^ (wi * k)) ^ m * (sj * gy ^ (composed_polynomial_evaluation * k)) * u ^ r := by
        rw [← hm]; ring
    _ = (upper_triangular_forces_zero_column * d ^ wi) ^ m * (excluded_index * d ^ composed_polynomial_evaluation) * u ^ r := by rw [ha, hb]
    _ = upper_triangular_forces_zero_column ^ m * excluded_index * u ^ r * d ^ r := by rw [← hm]; ring

theorem pair_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.coefficient_extraction_formula_linear_recurrence_and_polynomial_bounds (h : P.validity_conditions_ring_homomorphism_compatibility b c c' e) (he : 0 < e) (C : core_data_structure b x)
    {i j : fiber_index_type s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) :
    C.core_family_coeff i j m = (P.map_presentation b c e x.wit_ring_trunc_comp).branch_scalar
      ((P.auxiliary_polynomial_linear_recurrence_and_polynomial_bounds b c i j m (p + 1)).map (mapRingHom x.reduce_element)) (p + 1) := by
  classical
  have hG : (b.eqn_poly c).Monic := hyperbolic_graph_data.poly_c_is_monic b.core c
  have hB : (P.auxiliary_polynomial_linear_recurrence_and_polynomial_bounds b c i j m (p + 1)).map (mapRingHom x.reduce_element) =
      ((b.pair_data_map x.reduce_element).num_poly c (s.basis i) %ₘ (b.pair_data_map x.reduce_element).eqn_poly c) ^ m *
        ((b.pair_data_map x.reduce_element).num_poly c (s.basis j) %ₘ (b.pair_data_map x.reduce_element).eqn_poly c) *
          (P.pair_data_map x.reduce_element).poly_ring_2 ^ (p + 1) := by
    simp only [pair_data_linear_recurrence_and_polynomial_bounds.auxiliary_polynomial_linear_recurrence_and_polynomial_bounds, Polynomial.map_mul, Polynomial.map_pow, map_modByMonic _ hG,
      coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3, coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2]
    rfl
  have hn : ∀ t : C.to_multilinear_map.K, aeval t (P.map_presentation b c e x.wit_ring_trunc_comp).n = aeval t (P.pair_data_map x.reduce_element).n := by
    intro t
    show aeval t (P.n.map (witt_coeff_zero_ring_hom.comp x.wit_ring_trunc_comp)) = aeval t (P.n.map x.reduce_element)
    rw [x.wit_ring_trunc_comp_eq]
  have hp2 := (Fact.out : p.Prime).two_le
  unfold core_data_structure.core_family_coeff
  refine C.family.eval_function_on_good_pair C.good_triple.coordinate_field_transcendental_separable (h.projected_relation_preservation he C) ?_ (by omega) ?_
  · rw [C.shift_base_is_origin]
    exact C.core_power_in_ideal hm
  rw [C.red_x_component, C.red_y_component, C.shift_base_is_origin, hB, hn]
  obtain ⟨q, hq⟩ := (h.map x.reduce_element).polar
  have hsep := (b.pair_data_map x.reduce_element).implies_integrality C.to_multilinear_map
  have hd := (tangent_vector_iff_differential_nonzero hsep).1 (C.to_multilinear_map.core_implies_main_property_map_ring_hom_group.adjoin_subalgebra c).coordinate_field_transcendental_separable
  have ha := (b.pair_data_map x.reduce_element).evaluation_power_identity C.to_multilinear_map c i
  have hb := (b.pair_data_map x.reduce_element).evaluation_power_identity C.to_multilinear_map c j
  have hz := ((b.pair_data_map x.reduce_element).root_multiplicity_condition_ring_homomorphism_compatibility C.to_multilinear_map c).aeval_eq_zero
  have infimum_related_value : ∀ N : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)[X][Y],
      aevalAeval ((b.pair_data_map x.reduce_element).group_element_eval C.to_multilinear_map c) ((b.pair_data_map x.reduce_element).second_group_element_eval C.to_multilinear_map c)
        (N %ₘ (b.pair_data_map x.reduce_element).eqn_poly c) =
      aevalAeval ((b.pair_data_map x.reduce_element).group_element_eval C.to_multilinear_map c) ((b.pair_data_map x.reduce_element).second_group_element_eval C.to_multilinear_map c) N := by
    intro N
    rw [modByMonic_eq_sub_mul_div N ((b.pair_data_map x.reduce_element).eqn_poly c), map_sub, map_mul, hz, zero_mul, sub_zero]
  have every_mv_polynomial_is_bounded := congrArg
    (aevalAeval ((b.pair_data_map x.reduce_element).group_element_eval C.to_multilinear_map c) ((b.pair_data_map x.reduce_element).second_group_element_eval C.to_multilinear_map c)) hq
  simp only [map_sub, map_mul, map_pow, hz, zero_mul, sub_eq_zero, aevalAeval_C] at every_mv_polynomial_is_bounded
  simp only [map_mul, map_pow, infimum_related_value]
  exact field_power_identity_linear_recurrence_and_polynomial_bounds hd ha hb every_mv_polynomial_is_bounded hm

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
