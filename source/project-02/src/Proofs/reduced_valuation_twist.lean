module
public import Proofs.polynomial_reduction_commutes
public import Proofs.aeval_ratio_valuation
public import Proofs.partial_fraction_lift

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendence_cone_data k K]
  [CharP K p] [CommRing A] [Algebra (witt_vector_length_two p k) A] {σ : hyperbolic_graph_data} {x : σ.constraint_type_map_ring_hom_group → witt_vector_length_two p k}
  {M : perfect_ring_data p k K A} {z : A}
  {β : tower_data_linear_recurrence_and_polynomial_bounds σ} {y : β.tower_index → witt_vector_length_two p k}

open hyperbolic_graph_data tower_data_linear_recurrence_and_polynomial_bounds

namespace hyperbolic_graph_data.good_triple_structure

omit [IsAlgClosed k] [transcendence_cone_data k K] [CharP K p] in
theorem red_aeval_commute (M : perfect_ring_data p k K A) (y : β.tower_index → witt_vector_length_two p k) :
    M.red (aeval M.coord (tower_polynomial_pi y)) = aeval M.lift_to_extended_index (tower_polynomial_pi (constant_term_to_one_point y)) := by
  rw [M.red_commutes_with_aeval, ← map_tree_polynomial_construction_2]

omit [Fact p.Prime] [IsAlgClosed k] [transcendence_cone_data k K] [CharP K p] in
private theorem valuation_aeval_bounded {P : place_type_measure_minkowski_constructions k K} {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (valuation_unit_bound_valuation_derivation_degree P a) (pow_le_one' ht n)

variable (h : good_triple_structure x M z) (hy : tower_solution y x)
include h

omit [CharP K p] in
private theorem valuation_of_twist_formula {c : σ.Γ} {P : place_type_measure_minkowski_constructions k K} (hc : (h.local_deriv_bound c).good_function_structure_probabilistic_independence_bounds P) (s : σ.poly_degree_bound_structure) :
    P.1 (σ.section_aeval_ratio M.lift_to_extended_index (M.red z) (eqn_poly (constant_term_to_one_point x)) (num_poly_base (constant_term_to_one_point x)) s) =
      P.1 (M.red (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c s))) *
        WithZero.exp (((σ.wt s : ℤ) • finsupp_valuation k M.lift_to_extended_index) P) := by
  rw [h.core_implies_main_property_map_ring_hom_group.value c s, h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions.core_evaluation_step.valuation_exp_scaling ((h.condition_on_complement_places c P).1 hc),
    M.red_commutes_with_two_var_poly_eval, h.reduced_x_coordinate_formula, h.reduced_y_coordinate_formula, reduce_commutes_with_map_ring_hom_group_3]

omit [CharP K p] in
private theorem unit_valuation_iff_exponent_zero {c : σ.Γ} {P : place_type_measure_minkowski_constructions k K} (hc : (h.local_deriv_bound c).good_function_structure_probabilistic_independence_bounds P) (s : σ.poly_degree_bound_structure) :
    P.1 (M.red (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c s))) = 1 ↔
      valuation_exponential_condition ((σ.wt s : ℤ) • finsupp_valuation k M.lift_to_extended_index)
        (σ.section_aeval_ratio M.lift_to_extended_index (M.red z) (eqn_poly (constant_term_to_one_point x)) (num_poly_base (constant_term_to_one_point x)) s) P := by
  rw [valuation_exponential_condition, h.valuation_of_twist_formula hc s]
  constructor
  · intro e
    rw [e, one_mul]
  · intro e
    exact (mul_eq_right₀ WithZero.exp_ne_zero).1 e

omit [CharP K p] [IsAlgClosed k] [transcendence_cone_data k K] h in
private theorem sigma_action_indexed_coincidence (c : σ.Γ) (j : Fin 3) :
    σ.section_aeval_ratio M.lift_to_extended_index (M.red z) (eqn_poly (constant_term_to_one_point x)) (num_poly_base (constant_term_to_one_point x)) (σ.s c j) =
      σ.triple_section_aeval_ratio M.lift_to_extended_index (M.red z) (eqn_poly (constant_term_to_one_point x)) (num_poly_base (constant_term_to_one_point x)) c j := by
  change σ.specialized_aeval_ratio _ _ _ (σ.wt (σ.s c j)) _ = σ.specialized_aeval_ratio _ _ _ 4 _
  rw [σ.weight_eq_four]

omit [CharP K p] in
private theorem unit_valuation_at_fourth_power {c : σ.Γ} {P : place_type_measure_minkowski_constructions k K} (hc : (h.local_deriv_bound c).good_function_structure_probabilistic_independence_bounds P) (j : Fin 3) :
    P.1 (M.red (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (σ.s σ.base_point_of_sigma j)))) = 1 ↔
      valuation_exponential_condition (((4 : ℕ) : ℤ) • finsupp_valuation k M.lift_to_extended_index)
        (σ.triple_section_aeval_ratio M.lift_to_extended_index (M.red z) (eqn_poly (constant_term_to_one_point x)) (num_poly_base (constant_term_to_one_point x)) σ.base_point_of_sigma j)
        P := by
  rw [h.unit_valuation_iff_exponent_zero hc, σ.weight_eq_four, sigma_action_indexed_coincidence]

theorem xi_l_in_extended_set {P : place_type_measure_minkowski_constructions k K} (hP : P.1 M.lift_to_extended_index ≤ 1) : M.coord ∈ M.bounded_lift_subalgebra (evaluated_polynomial_element x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.exists_good_tuple P
  have hA := h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions
  have hex := ((hA.local_deriv_bound σ.base_point_of_sigma).togood_parametrization_structure.valuation_bound_iff_condition P).1
    (by rw [← eval_at_gamma, hA.eval_at_gamma_eq]; exact hP)
  have hmul := h.cross_coordinate_recurrence c σ.base_point_of_sigma
  rw [h.base_case_coordinates.1] at hmul
  exact perfect_ring_data.integral_closure_divisibility (hc.aeval_in_module _) ((h.unit_valuation_at_fourth_power hc 0).2 hex)
    (hc.aeval_in_module _) hmul

include hy

omit [CharP K p] in
theorem core_branch_property : β.branch_data_conditions M.lift_to_extended_index
    (σ.section_aeval_ratio M.lift_to_extended_index (M.red z) (eqn_poly (constant_term_to_one_point x)) (num_poly_base (constant_term_to_one_point x)))
    (tower_polynomial_pi (constant_term_to_one_point y)) (tower_value_map (constant_term_to_one_point y)) :=
  (hy.map witt_coeff_zero_ring_hom).core_branch_property h.core_implies_main_property_map_ring_hom_group

theorem membership_under_small_valuation (i : Fin β.r) {P : place_type_measure_minkowski_constructions k K}
    (hP : P.1 (M.red (aeval M.coord (tower_polynomial_pi y)) - algebraMap k K (witt_coeff_zero_ring_hom (tower_value_map y i))) < 1) :
    M.has_bounded_lift (evaluated_polynomial_element x M.coord z) P
      (aeval M.coord (tower_polynomial_pi y) - algebraMap (witt_vector_length_two p k) A (tower_value_map y i)) := by
  rw [red_aeval_commute] at hP
  obtain ⟨e, -, -, h_nonneg_19, h_pow_le_one_3, htop, hbot⟩ := (h.core_branch_property hy).over_set_definition P i hP
  obtain ⟨c, hc⟩ := h.exists_good_tuple P
  obtain ⟨κ, hκ, frame_derivative_formula⟩ := h.evaluation_of_sl2_at_point c
  have hfac : (aeval M.coord (tower_polynomial_pi y) - algebraMap (witt_vector_length_two p k) A (tower_value_map y i)) *
      aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (β.bot i e)) =
      aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (β.top i e)) *
        aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c β.eta) ^ (e.val + 1) := by
    obtain ⟨q, hq⟩ := hy.identities.factor i e
    have e0 := congrArg (aevalAeval M.coord z) hq
    rw [map_sub, map_mul (aevalAeval M.coord z) (eqn_poly_base x), h.aeval_eq_zero, zero_mul, sub_eq_zero] at e0
    simp only [map_mul, map_pow, frame_derivative_formula, aevalAeval_C, map_sub, aeval_C, β.weight_zero_below_threshold] at e0
    refine (hκ.pow (σ.wt (β.bot i e))).mul_right_cancel ?_
    rw [β.weight_zero_below_threshold]
    linear_combination e0
  have hw := h.valuation_of_twist_formula hc β.eta
  have h_z_nonneg : M.red (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c β.eta)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hw
    exact h_nonneg_19 ((Valuation.zero_iff _).1 hw)
  have jac_det_field : P.to_fin_conversion (M.red (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c β.eta))) ≤ 1 := by
    rw [P.v_factors_through_W h_nonneg_19, P.v_factors_through_W h_z_nonneg, ← WithZero.exp_add] at hw
    have := WithZero.exp_injective hw
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  exact perfect_ring_data.is_integral_of_eq_mul_pow hfac (hc.aeval_in_module _) ((h.unit_valuation_iff_exponent_zero hc _).2 hbot)
    (hc.aeval_in_module _) ((h.unit_valuation_iff_exponent_zero hc _).2 htop) (hc.aeval_in_module _) h_z_nonneg jac_det_field

omit hy in
theorem membership_under_large_valuation (y : β.tower_index → witt_vector_length_two p k) {P : place_type_measure_minkowski_constructions k K} (hP : 1 < P.1 M.lift_to_extended_index) :
    M.has_bounded_lift (evaluated_polynomial_element x M.coord z) P (aeval M.coord (tower_polynomial_pi y)) := by
  have hA := h.core_implies_main_property_map_ring_hom_group.toextended_polynomial_valuation_conditions
  obtain ⟨c, hc⟩ := h.exists_good_tuple P
  have hmul : M.coord * aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (σ.s σ.base_point_of_sigma 0)) =
      aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (σ.s σ.base_point_of_sigma 1)) := by
    have hm := h.cross_coordinate_recurrence c σ.base_point_of_sigma
    rwa [h.base_case_coordinates.1] at hm
  have hex := ((hA.local_deriv_bound σ.base_point_of_sigma).togood_parametrization_structure.free P).resolve_left fun e => (not_le.2 hP) (by
    rw [← hA.eval_at_gamma_eq]
    exact ((hA.local_deriv_bound σ.base_point_of_sigma).togood_parametrization_structure.valuation_bound_iff_condition P).2 e)
  have h1 := (h.unit_valuation_at_fourth_power hc 1).2 hex
  have hN1 : IsUnit (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (σ.s σ.base_point_of_sigma 1))) :=
    M.red_nonzero_is_unit _ fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have huw : M.coord * (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (σ.s σ.base_point_of_sigma 0)) *
      Ring.inverse (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (σ.s σ.base_point_of_sigma 1)))) = 1 := by
    rw [← mul_assoc, hmul, Ring.mul_inverse_cancel _ hN1]
  have hw := perfect_ring_data.integral_closure_divisibility (hc.aeval_in_module _) h1 (hc.aeval_in_module _)
    (u := aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (σ.s σ.base_point_of_sigma 0)) *
      Ring.inverse (aevalAeval (h.local_deriv_bound c).x (h.local_deriv_bound c).y (index_zero_index_type_constructors_3 x c (σ.s σ.base_point_of_sigma 1))))
    (by rw [mul_assoc, Ring.inverse_mul_cancel _ hN1, mul_one])
  have hrw := eq_inv_of_mul_eq_one_right (by rw [← map_mul, huw, map_one] : M.red M.coord * M.red _ = 1)
  have xi_ne_zero : M.lift_to_extended_index ≠ 0 := fun e => by simp [e] at hP
  refine perfect_ring_data.is_integral_aeval_monic huw hw ?_ (perfect_ring_data.is_integral_of_val_le_one hw ?_ ?_) (monic_tree_polynomial_construction y)
  · rw [hrw, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hP
  · rw [hrw]
    exact inv_ne_zero xi_ne_zero
  · rw [hrw, ← zpow_neg_one, P.valuation_int_pow_scales]
    have := hA.quotient_formally_unramified_five_adic_dvr_construction P
    linarith

theorem frobenius_trace_expansion (hk : char_not_divides_up_to_c k (σ.degree_param_map_ring_hom_group * β.d)) (F : regular_lift_structure M (evaluated_polynomial_element x M.coord z))
    {f : K} (hf : f ∈ def_zsmul_submodule k M.lift_to_extended_index (p + 1)) :
    F.scaled_coord_function f = ∑ i, eval_finite_support_sum k (aeval M.lift_to_extended_index (tower_polynomial_pi (constant_term_to_one_point y)))
      (valuation_indicator_function_linear_recurrence_and_polynomial_bounds (aeval M.lift_to_extended_index (tower_polynomial_pi (constant_term_to_one_point y))) (witt_coeff_zero_ring_hom (tower_value_map y i))
        (f / dual_derivation k M.lift_to_extended_index (aeval M.lift_to_extended_index (tower_polynomial_pi (constant_term_to_one_point y))) ^ (p + 1) *
          lifted_element_def (tower_value_map y i) (aeval M.lift_to_extended_index (tower_polynomial_pi (constant_term_to_one_point y))))) := by
  have hB := h.core_branch_property hy
  have moller_character_formula := β.d_pos
  have hn := σ.sigma_field_degree_at_least_eight
  have hξ : ∀ P : place_type_measure_minkowski_constructions k K, P.1 (M.red (aeval M.coord (tower_polynomial_pi y))) ≤ 1 → P.1 M.lift_to_extended_index ≤ 1 := by
    intro P ht
    by_contra hP
    have h1 := (hB.infinity P hP).2
    rw [red_aeval_commute] at ht
    have := (P.valuation_le_one_implies_int_val_nonneg _).2 ht
    omega
  rw [← red_aeval_commute M y]
  refine F.partial_fraction_decomposition_linear_recurrence_and_polynomial_bounds h.separating_polynomial_def h.membership_in_span (by rw [red_aeval_commute]; exact hB.separating_polynomial_def)
    hB.injective (fun i P hP => ⟨h.membership_under_small_valuation hy i hP, ?_⟩)
    (fun P hP => ⟨h.membership_under_large_valuation y (lt_of_not_ge fun c => (not_le.2 hP) ?_), ?_⟩)
    (fun P h1 hP => ⟨?_, ?_⟩) hf
  · rw [red_aeval_commute] at hP ⊢
    obtain ⟨e, he, -⟩ := hB.over_set_definition P i hP
    have := hk (e.val + 1) (Nat.succ_pos _) (by have := e.isLt; omega)
    have coroot_commutes_with_other_e : P.to_fin_conversion (aeval M.lift_to_extended_index (tower_polynomial_pi (constant_term_to_one_point y)) - algebraMap k K (witt_coeff_zero_ring_hom (y (.value i)))) =
        e.val + 1 := he
    rw [coroot_commutes_with_other_e]
    exact_mod_cast this
  · rw [red_aeval_commute]
    exact valuation_aeval_bounded c _
  · have hP' : ¬P.1 M.lift_to_extended_index ≤ 1 := fun c => (not_le.2 hP) (by rw [red_aeval_commute]; exact valuation_aeval_bounded c _)
    rw [red_aeval_commute, (hB.infinity P hP').2]
    have := hk β.d moller_character_formula (Nat.le_mul_of_pos_left _ (by omega))
    push_cast
    exact neg_ne_zero.2 this
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (h.xi_l_in_extended_set (hξ P hP))) (aeval_mem_adjoin_singleton _ _)
  · have hs : transcendental_separable_field_extension_valuation k (M.red (aeval M.coord (tower_polynomial_pi y))) := by rw [red_aeval_commute]; exact hB.separating_polynomial_def
    rw [eq_char_p_frobenius_coefficients hs P, red_aeval_commute]
    refine hB.quotient_formally_unramified_five_adic_dvr_construction P (hξ P hP) fun i => ?_
    have := (h1 i).ge
    rw [red_aeval_commute] at this
    exact not_lt.2 this

end hyperbolic_graph_data.good_triple_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
