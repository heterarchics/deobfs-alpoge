module
public import Proofs.bounded_approximation_structure
public import Proofs.frame_size_recurrence_bound
public import Proofs.frame_coefficient_recurrence

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} {C : global_covering_structure la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem core_satisfies_condition (c : s.σ.Γ) : coeff_one_and_degree_le s.σ.degree_param_map_ring_hom_group (C.G c) := by
  have e : (C.G c).natDegree = s.σ.degree_param_map_ring_hom_group := (C.affine_open_contains_evaluation_range c).nat_degree_equals_A_degree s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition.monic.coeff_natDegree

variable (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (h : C.bounded_approximation_structure J b)
include hG hs h

omit hs in
private theorem bounded_approximation_structure.exists_related_frame (η : s.extended_vertex_type) :
    ∃ L : hilbert_iancu_data Empty X.F, L.model_bounded (make_size_from_height_scaled X.F J) (G^[2] b) ∧ L.good_pair_condition_lattice_auxiliary_polynomial s.σ.degree_param_map_ring_hom_group (s.weight_map_extended_vertex_fiber_types η) ∧
      transcendental_pair_structure (C.eval_at_gamma (s.vertex_projection η)) (C.eval2_at_gamma (s.vertex_projection η)) L.G ∧
      (C.build_frame η).T = L.var_image (C.eval_at_gamma (s.vertex_projection η)) := by
  rcases η with c | v
  · refine ⟨⟨C.G c, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩, ⟨hG.weight_dominate 2 (h.eqn_poly c),
      (make_size_from_height_scaled X.F J).indeterminate_size_bound hG (i := 1), (make_size_from_height_scaled X.F J).size_zero_le_iterated_bound hG, (make_size_from_height_scaled X.F J).lam_ge_1 hG,
      (make_size_from_height_scaled X.F J).lam_ge_1 hG, (make_size_from_height_scaled X.F J).poly_height_instance.lam_ge_1 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨core_satisfies_condition c, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩, (C.affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition, ?_⟩
    simp [hilbert_iancu_data.var_image, hilbert_iancu_data.derivative_poly, global_covering_structure.build_frame, global_covering_structure.eta_map, graph_data_with_weight_condition.vertex_projection]
  · have kernel_nonzero : C.a v.1.2.2 - C.a v.1.2.1 ≠ 0 := sub_ne_zero.2 (C.injective.ne (Ne.symm v.2.1))
    have boolean_component_weight : ∀ a, (make_size_from_height_scaled X.F J).size (C.a a) ≤ G^[0] b := h.value
    have hr : (make_size_from_height_scaled X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[1] b :=
      (make_size_from_height_scaled X.F J).norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (boolean_component_weight _) (boolean_component_weight _)
    refine ⟨⟨C.G s.σ.base_point_of_sigma, C.π, C.a v.1.2.1, C.a v.1.2.2 - C.a v.1.2.1, (C.a v.1.2.2 - C.a v.1.2.1)⁻¹, 1,
      Empty.elim, Empty.elim⟩, ⟨hG.weight_dominate 2 (h.eqn_poly _), hG.weight_dominate 2 h.poly, hG.weight_dominate 2 (h.value _),
      hG.up hr (by norm_num), ?_, (make_size_from_height_scaled X.F J).poly_height_instance.lam_ge_1 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨core_satisfies_condition _, C.monic, mul_inv_cancel₀ kernel_nonzero⟩, (C.affine_open_contains_evaluation_range _).poly_c_g_satisfies_condition, ?_⟩
    · show (make_size_from_height_scaled X.F J).size (C.a v.1.2.2 - C.a v.1.2.1)⁻¹ ≤ _
      rw [size_inv_eq_size]
      exact hG.up hr (by norm_num)
    · simp [hilbert_iancu_data.var_image, hilbert_iancu_data.derivative_poly, global_covering_structure.build_frame, global_covering_structure.eta_map, graph_data_with_weight_condition.vertex_projection,
        div_eq_inv_mul]

omit hs in
theorem bounded_approximation_structure.size_bound_single_element (η : s.extended_vertex_type) {u : X.K} (hu : C.bounded_approximation_predicate J (s.vertex_projection η) b u)
    (hreg : (C.build_frame η).is_integral_over_adjoin u) : (make_size_from_height_scaled X.F J).poly_height_instance.size ((C.build_frame η).trace_polynomial u) ≤ iterated_99_composition G b := by
  obtain ⟨L, hL, h_approx_cond_2, hxy, hT⟩ := bounded_approximation_structure.exists_related_frame hG h η
  have hn : 0 < s.σ.degree_param_map_ring_hom_group := by
    have := s.σ.two_le
    unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
    omega
  have hm : 0 < s.weight_map_extended_vertex_fiber_types η := by cases η <;> simp [graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types, s.β.d_pos]
  exact hG.bounded_iterate_implies_one_step (n := 2 + 120) (by norm_num)
    (hilbert_iancu_data.model_bounded.size_bound_single_element hG hL hn hm h_approx_cond_2 hxy hT (approximable_by_bounded_polys.mono hu (hG.weight_dominate 2 le_rfl)) hreg)

omit hs in
theorem bounded_approximation_structure.size_bound_product_elements (η : s.extended_vertex_type) {κ : Type} [Fintype κ] (hκ : Nat.card κ ≤ b) {u : κ → X.K}
    (hu : ∀ a, C.bounded_approximation_predicate J (s.vertex_projection η) b (u a)) (hreg : ∀ a, (C.build_frame η).is_integral_over_adjoin (u a)) {γ : κ → ℕ}
    (hγ : ∀ a, γ a ≤ b) : (make_size_from_height_scaled X.F J).poly_height_instance.size ((C.build_frame η).trace_polynomial (∏ a, u a ^ γ a)) ≤ iterated_99_composition^[2] G b := by
  have hH := hG.iterate_f_omega_is_fast_growing 1
  have hu1 : ∀ a, C.bounded_approximation_predicate J (s.vertex_projection η) ((iterated_99_composition^[1] G)^[1] b) (u a ^ γ a) :=
    fun a => approximable_by_bounded_polys.pow hH (i := 0) (hu a) (hγ a)
  have hp : C.bounded_approximation_predicate J (s.vertex_projection η) ((iterated_99_composition^[1] G)^[2] b) (∏ a, u a ^ γ a) :=
    approximable_by_bounded_polys.finset_prod_x hH (i := 1) (hH.fintype_card_le_iterated_growth (hH.weight_dominate 1 hκ)) fun a _ => hu1 a
  have h_level_bounds : (C.build_frame η).is_integral_over_adjoin (∏ a, u a ^ γ a) := IsIntegral.prod _ fun a _ => (hreg a).pow _
  exact hG.bounded_composite_iterate_bound (k := 1) (n := 3) (by norm_num) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 1) (l := 1) (i := 2) le_rfl
    (bounded_approximation_structure.size_bound_single_element hG (h.mono (hH.weight_dominate 2 le_rfl)) η hp h_level_bounds))

theorem bounded_approximation_structure.size_bound_dual_map (η : s.extended_vertex_type) {u : X.K} (hu : C.bounded_approximation_predicate J (s.vertex_projection η) b u)
    (hreg : (C.build_frame η).is_integral_over_adjoin u) : (make_size_from_height_scaled X.F J).half_module.size ((C.build_frame η).charpoly_monomial_sum u) ≤ iterated_99_composition^[2] G b := by
  have hH := hG.iterate_f_omega_is_fast_growing 1
  have total_coeff_degree : (C.build_frame η).intermediate_bound = s.σ.degree_param_map_ring_hom_group * s.weight_map_extended_vertex_fiber_types η := C.finrank_of_adjoin_eta η
  have hD : (C.build_frame η).intermediate_bound ≤ (iterated_99_composition^[1] G)^[4] b := by
    rw [total_coeff_degree]
    exact hH.dual_scalar_mul_le (hs.model.degree_param_bound hH (i := 0)) (hH.up (hs.s_eta_bound hH (i := 0) η) (by norm_num))
  have pred_trace : ∀ j < (C.build_frame η).intermediate_bound,
      (make_size_from_height_scaled X.F J).poly_height_instance.size ((C.build_frame η).trace_polynomial (u ^ (j + 1))) ≤ (iterated_99_composition^[1] G)^[6] b := by
    intro j hj
    have hp : C.bounded_approximation_predicate J (s.vertex_projection η) ((iterated_99_composition^[1] G)^[5] b) (u ^ (j + 1)) :=
      approximable_by_bounded_polys.pow hH (i := 4) (approximable_by_bounded_polys.mono hu (hH.weight_dominate 4 le_rfl)) (le_trans (by omega) hD)
    exact hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 1) (l := 1) (i := 5) le_rfl
      (bounded_approximation_structure.size_bound_single_element hG (h.mono (hH.weight_dominate 5 le_rfl)) η hp (hreg.pow _))
  exact hG.bounded_composite_iterate_bound (k := 1) (n := 7) (by norm_num) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 1) (l := 1) (i := 6) le_rfl
    (Frame.is_integral_over_adjoin.size_bound_dual_map hG hreg (hD.trans (hH.up le_rfl (by norm_num))) pred_trace))

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
