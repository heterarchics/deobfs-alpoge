module
public import Proofs.iterate_approximation_relation
public import Proofs.line_bundle_size_bounds
public import Proofs.polynomial_size_bound_iteration
public import Proofs.approximation_transfer_bounds
public import Proofs.global_polynomial_existence

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} {C : global_covering_structure la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem size_bound_iterated {H : ℕ → ℕ} (hH : good_function_structure_probabilistic_independence_bounds H) {i : ℕ} {A : s.σ.Γ} {N : X.F[X][Y]} {u : X.K}
    (hE : (make_size_from_height_scaled X.F J).half_module.size (C.G A) ≤ H^[i] b) (hN : C.structure_degree_aeval_condition A N u)
    (hu : C.bounded_approximation_predicate J A (H^[i] b) u) : (make_size_from_height_scaled X.F J).half_module.size N ≤ H^[i + 60] b := by
  have total_coeff_degree : N.degree < (C.G A).natDegree := by
    rw [(C.affine_open_contains_evaluation_range A).nat_degree_equals_A_degree s.σ.two_le]
    exact hN.degree_lt
  have hu' : approximable_by_bounded_polys X.F J (C.eval_at_gamma A) (C.eval2_at_gamma A) (H^[i] b)
      (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N) := by
    rw [hN.eq]
    exact hu
  exact transcendental_pair_structure.polynomial_size_bound_iteration hH (C.affine_open_contains_evaluation_range A).poly_c_g_satisfies_condition hE total_coeff_degree hu'

variable (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (h : C.bounded_approximation_structure J b)
  {A B : s.σ.Γ} {P : pair_data_linear_recurrence_and_polynomial_bounds X.F} (hP : C.structure_main_properties A B P)
include hG hs h

omit hs in
theorem bounded_approximation_structure.size_bound_single_iteration {N : X.F[X][Y]} {u : X.K} (hN : C.structure_degree_aeval_condition A N u) (hu : C.bounded_approximation_predicate J A b u) :
    (make_size_from_height_scaled X.F J).half_module.size N ≤ iterated_99_composition G b :=
  hG.bounded_iterate_implies_one_step (n := 0 + 60) (by norm_num) (size_bound_iterated hG (i := 0) (h.eqn_poly A) hN hu)

include hP

omit hs in
theorem bounded_approximation_structure.numerator_size_bound : (make_size_from_height_scaled X.F J).half_module.size P.num ≤ iterated_99_composition^[2] G b := by
  have hH := hG.iterate_f_omega_is_fast_growing 1
  have h1 : C.bounded_approximation_predicate J A ((iterated_99_composition^[1] G)^[1] b) (C.derivative_aeval_at_gamma A) := h.derivative_aeval_at_gamma hG A A
  have h0 : C.bounded_approximation_predicate J A ((iterated_99_composition^[1] G)^[1] b) (C.ratio_of_coefficients A B 1) := (h.ratio A B 1).mono (hH.weight_dominate 1 le_rfl)
  have hE : (make_size_from_height_scaled X.F J).half_module.size (C.G A) ≤ (iterated_99_composition^[1] G)^[2] b := hH.weight_dominate 2 (h.eqn_poly A)
  exact hG.bounded_composite_iterate_bound (k := 1) (n := 2 + 60) (by norm_num)
    (size_bound_iterated hH hE hP.num (approximable_by_bounded_polys.mul hH h0 h1))

omit hs in
theorem bounded_approximation_structure.denominator_size_bound : (make_size_from_height_scaled X.F J).half_module.size P.den ≤ iterated_99_composition^[2] G b := by
  have hH := hG.iterate_f_omega_is_fast_growing 1
  have h1 : C.bounded_approximation_predicate J A ((iterated_99_composition^[1] G)^[1] b) (C.derivative_aeval_at_gamma A) := h.derivative_aeval_at_gamma hG A A
  have h0 : C.bounded_approximation_predicate J A ((iterated_99_composition^[1] G)^[1] b) (C.ratio_of_coefficients A B 0) := (h.ratio A B 0).mono (hH.weight_dominate 1 le_rfl)
  have hE : (make_size_from_height_scaled X.F J).half_module.size (C.G A) ≤ (iterated_99_composition^[1] G)^[2] b := hH.weight_dominate 2 (h.eqn_poly A)
  exact hG.bounded_composite_iterate_bound (k := 1) (n := 2 + 60) (by norm_num)
    (size_bound_iterated hH hE hP.den (approximable_by_bounded_polys.mul hH h0 h1))

theorem bounded_approximation_structure.n_size_bound : (make_size_from_height_scaled X.F J).poly_height_instance.size P.n ≤ iterated_99_composition G b := by
  rw [hP.n_eq]
  have hpd : s.σ.degree_param_map_ring_hom_group ≤ G^[0 + 3] b := hs.model.degree_param_bound (i := 0) hG
  have hE : (make_size_from_height_scaled X.F J).half_module.size (C.G A) ≤ G^[3] b := hG.weight_dominate 3 (h.eqn_poly A)
  have hd : (make_size_from_height_scaled X.F J).poly_height_instance.size (C.abbrev_polynomial_in_X A) ≤ G^[3 + 9] b := (make_size_from_height_scaled X.F J).bivariate_poly_size_bound_monomial_size_bound_group hG hpd hE
  have hk : s.four_sigma_squared ≤ G^[3 + 9] b := hG.up (hs.four_sigma_squared_bound (i := 0) hG) (by norm_num)
  exact hG.bounded_iterate_implies_one_step (n := 3 + 9 + 1) (by norm_num) ((make_size_from_height_scaled X.F J).poly_height_instance.two_pow_q_le_C hG hd hk)

theorem bounded_approximation_structure.size_bound_perturbed_var_map_bounds : (make_size_from_height_scaled X.F J).half_module.size P.poly_ring_2 ≤ iterated_99_composition^[2] G b := by
  have hH := hG.iterate_f_omega_is_fast_growing 1
  have hn : (make_size_from_height_scaled X.F J).poly_height_instance.size P.n ≤ (iterated_99_composition^[1] G)^[1] b := h.n_size_bound hG hs hP
  have hx : C.bounded_approximation_predicate J A ((iterated_99_composition^[1] G)^[0 + 1] b) (C.eval_at_gamma A) := approximable_by_bounded_polys.left hH
  have ha := approximable_by_bounded_polys.aeval hH hx hn
  have hpd : s.σ.degree_param_map_ring_hom_group ≤ (iterated_99_composition^[1] G)^[1] b :=
    hG.bounded_iterate_implies_one_step (n := 0 + 3) (by norm_num) (hs.model.degree_param_bound (i := 0) hG)
  have h1 : C.bounded_approximation_predicate J A ((iterated_99_composition^[1] G)^[1] b) (C.derivative_aeval_at_gamma A) := h.derivative_aeval_at_gamma hG A A
  have hp := approximable_by_bounded_polys.pow hH h1 hpd
  have hq := approximable_by_bounded_polys.div_at_succ hH ha (hp.up hH (by norm_num))
  have hE : (make_size_from_height_scaled X.F J).half_module.size (C.G A) ≤ (iterated_99_composition^[1] G)^[1 + 5 + 1] b := hH.weight_dominate _ (h.eqn_poly A)
  exact hG.bounded_composite_iterate_bound (k := 1) (n := 1 + 5 + 1 + 60) (by norm_num) (size_bound_iterated hH hE hP.polar hq)

theorem bounded_approximation_structure.chi_size_bound : (make_size_from_height_scaled X.F J).half_module.size P.χ ≤ iterated_99_composition^[3] G b := by
  rw [hP.eqn]
  have hH := hG.iterate_f_omega_is_fast_growing 2
  have h_j_eq_comp : iterated_99_composition G b ≤ (iterated_99_composition^[2] G)^[1] b := hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) le_rfl (by norm_num)
  have hpd : s.σ.degree_param_map_ring_hom_group ≤ (iterated_99_composition^[2] G)^[1] b :=
    (hG.bounded_iterate_implies_one_step (n := 0 + 3) (by norm_num) (hs.model.degree_param_bound (i := 0) hG)).trans h_j_eq_comp
  have h0 : C.bounded_approximation_predicate J A ((iterated_99_composition^[2] G)^[1] b) (C.ratio_of_coefficients A B 0) := (h.ratio A B 0).mono (hH.weight_dominate 1 le_rfl)
  have h1 : C.bounded_approximation_predicate J A ((iterated_99_composition^[2] G)^[1 + 1] b) (C.derivative_aeval_at_gamma B) := (h.derivative_aeval_at_gamma hG A B).mono (h_j_eq_comp.trans (hH.up le_rfl (by norm_num)))
  have hu : C.bounded_approximation_predicate J A ((iterated_99_composition^[2] G)^[1 + 1 + 1] b) (C.def_witt_vector_element_perturbed_var_map_bounds A B) :=
    approximable_by_bounded_polys.mul hH (approximable_by_bounded_polys.pow hH h0 hpd) h1
  have hb : b ≤ (iterated_99_composition^[2] G)^[3] b := hH.weight_dominate 3 le_rfl
  have hc := bounded_approximation_structure.size_bound_dual_map hG (hs.mono hb) (h.mono hb) (.inl A) hu (C.holds_for_perturbed_var_map_bounds A B).1
  exact hG.bounded_composite_iterate_bound (k := 2) (n := 3 + 1) (by norm_num) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 2) le_rfl hc)

theorem bounded_approximation_structure.power_size_bound_perturbed_var_map_bounds : (make_size_from_height_scaled X.F J).poly_height_instance.size (P.def_pushforward_compose_group ^ s.four_sigma_squared) ≤ iterated_99_composition^[4] G b := by
  have hH := hG.iterate_f_omega_is_fast_growing 3
  have hχ : (make_size_from_height_scaled X.F J).half_module.size P.χ ≤ (iterated_99_composition^[3] G)^[1] b := h.chi_size_bound hG hs hP
  have hc0 : (make_size_from_height_scaled X.F J).poly_height_instance.size (P.χ.coeff 0) ≤ (iterated_99_composition^[3] G)^[1 + 1] b :=
    (make_size_from_height_scaled X.F J).poly_height_instance.coeff_bound_via_house hH hχ 0
  have hc : (make_size_from_height_scaled X.F J).size P.lcInv ≤ (iterated_99_composition^[3] G)^[1 + 1 + 1] b := by
    rw [hP.lcInv, global_covering_structure.abbrev_inverse_coefficient, size_inv_eq_size, ← hP.eqn]
    exact (make_size_from_height_scaled X.F J).coeff_bound_via_house hH hc0 _
  have hm : (make_size_from_height_scaled X.F J).poly_height_instance.size P.def_pushforward_compose_group ≤ (iterated_99_composition^[3] G)^[3 + 1] b :=
    (make_size_from_height_scaled X.F J).poly_height_instance.dual_scalar_mul_le hH ((make_size_from_height_scaled X.F J).constant_poly_size_bound hH hc) (hc0.trans (hH.up le_rfl (by norm_num)))
  have hk : s.four_sigma_squared ≤ (iterated_99_composition^[3] G)^[3 + 1] b :=
    hH.up (i := 1) (hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1)
      (hG.bounded_iterate_implies_one_step (n := 0 + 5) (by norm_num) (hs.four_sigma_squared_bound (i := 0) hG)) (by norm_num)) (by norm_num)
  exact hG.bounded_composite_iterate_bound (k := 3) (n := 3 + 1 + 1) (by norm_num) ((make_size_from_height_scaled X.F J).poly_height_instance.two_pow_q_le_C hH hm hk)

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
