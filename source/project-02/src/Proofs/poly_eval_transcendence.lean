module
public import Proofs.admissible_family
public import Proofs.transcendence_basis_discriminant

@[expose] public section

noncomputable section

open NumberField Module Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (basis_count_formula s.σ.g d) → X.K} (C : global_covering_structure la X e)

omit C in
theorem aeval_commutes_with_algebra_map_perturbed_var_map_bounds (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.convex_closure))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

theorem transcendental_element_perturbed_var_map_bounds (c : s.σ.Γ) : Transcendental X.F (C.eval_at_gamma c) :=
  (C.affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition.transcendental

theorem derivative_inverse_identity (c : s.σ.Γ) :
    dual_derivation X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (dual_derivation X.F X.x (C.eval_at_gamma c)) = 1 := by
  have hx := transcendental_implies_valuation_condition X.convex_closure X.L X.transcendental
  have hu := transcendental_implies_valuation_condition X.convex_closure X.L (C.transcendental_element_perturbed_var_map_bounds c)
  rw [commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L X.transcendental, mul_comm, ← tangent_vector_chain_rule hx hu, differential_at_tangent_vector_of_unit hx]

theorem evaluation_identity_under_extension (c : s.σ.Γ) {k : ℕ} {w : X.K} {N : X.F[X][Y]}
    (hN : X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (C.eval_at_gamma c) (C.eval2_at_gamma c) (C.G c) k w N) :
    aeval_ratio_derivative_power (algebraMap X.K X.L (C.eval_at_gamma c)) (algebraMap X.K X.L (C.eval2_at_gamma c))
        ((C.G c).map (mapRingHom (algebraMap X.F X.convex_closure))) s.σ.degree_param_map_ring_hom_group k
        (N.map (mapRingHom (algebraMap X.F X.convex_closure))) =
      algebraMap X.K X.L w * dual_derivation X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma c)) (algebraMap X.K X.L X.x) ^ k := by
  obtain ⟨-, hP, -⟩ := (C.affine_open_contains_evaluation_range c).map_ne_zero_2
  have h1 := congrArg (algebraMap X.K X.L) hN.eq
  have h2 := C.derivative_inverse_identity c
  have hP' : algebraMap X.K X.L (C.jensen_bihomomorphism c) ≠ 0 := (_root_.map_ne_zero _).2 hP
  rw [aeval_ratio_derivative_power, derivative_map, aeval_commutes_with_algebra_map_perturbed_var_map_bounds, aeval_commutes_with_algebra_map_perturbed_var_map_bounds,
    div_eq_iff (pow_ne_zero _ hP')]
  simp only [map_mul, map_pow] at h1
  have h3 : (dual_derivation X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma c)) (algebraMap X.K X.L X.x) *
      algebraMap X.K X.L (dual_derivation X.F X.x (C.eval_at_gamma c))) ^ k = 1 := by rw [h2, one_pow]
  have hn : s.σ.degree_param_map_ring_hom_group = 8 * s.σ.g - 8 := rfl
  rw [hn]
  linear_combination (-(algebraMap X.K X.L (aevalAeval (C.eval_at_gamma c) (C.eval2_at_gamma c) N))) * h3 +
    dual_derivation X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma c)) (algebraMap X.K X.L X.x) ^ k * h1

omit C in
theorem commutes_with_map_perturbed_var_map_bounds_2 (u : Fin 3 → X.K) :
    ratio_first_second (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (ratio_first_second u) :=
  (map_div₀ _ _ _).symm

omit C in
theorem commutes_with_map_perturbed_var_map_bounds_3 (u : Fin 3 → X.K) :
    ratio_first_third (fun j => algebraMap X.K X.L (u j)) = algebraMap X.K X.L (ratio_first_third u) :=
  (map_div₀ _ _ _).symm

theorem eval_norm_eq_weighted_monomial {Nf : s.σ.poly_degree_bound_structure → X.F[X][Y]} {W : s.σ.poly_degree_bound_structure → X.K} (u : s.σ.poly_degree_bound_structure)
    (hN : X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (C.eval_at_gamma s.σ.base_point_of_sigma) (C.eval2_at_gamma s.σ.base_point_of_sigma) (C.G s.σ.base_point_of_sigma) (s.σ.wt u) (W u)
      (Nf u)) :
    s.σ.section_aeval_ratio (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_closure)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_closure))) u =
      algebraMap X.K X.L (W u) *
        dual_derivation X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L X.x) ^ s.σ.wt u :=
  C.evaluation_identity_under_extension _ hN

theorem finite_cover_decomposition {Nf : s.σ.poly_degree_bound_structure → X.F[X][Y]} {W : s.σ.poly_degree_bound_structure → X.K} {t : X.F} (ht : t ≠ 0)
    (hW : ∀ u, W u ∈ X.core_K_indexed (s.σ.wt u))
    (hN : ∀ u, X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (C.eval_at_gamma s.σ.base_point_of_sigma) (C.eval2_at_gamma s.σ.base_point_of_sigma) (C.G s.σ.base_point_of_sigma) (s.σ.wt u)
      (W u) (Nf u))
    (eventually_near_zero_2 : ∀ c j, W (s.σ.s c j) = t • triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) j) :
    s.σ.extended_polynomial_valuation_conditions (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_closure)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_closure))) ∧
      (∀ c, s.σ.eval_at_gamma (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_closure)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_closure))) c = algebraMap X.K X.L (C.eval_at_gamma c)) ∧
      ∀ c, s.σ.eval2_at_gamma (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma))
        (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_closure)))
        (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_closure))) c = algebraMap X.K X.L (C.eval2_at_gamma c) := by
  have hu0 := C.transcendental_element_perturbed_var_map_bounds s.σ.base_point_of_sigma
  have h_n_ne_zero : ∀ c j, s.σ.triple_section_aeval_ratio (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma))
      (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_closure)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_closure))) c j =
      algebraMap X.F X.convex_closure t • (algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) j) *
        dual_derivation X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L X.x) ^ 4) := by
    intro c j
    have h := C.eval_norm_eq_weighted_monomial (s.σ.s c j) (hN (s.σ.s c j))
    rw [s.σ.weight_eq_four c j, eventually_near_zero_2 c j] at h
    rw [hyperbolic_graph_data.triple_section_aeval_ratio, ← s.σ.weight_eq_four c j]
    refine h.trans ?_
    rw [s.σ.weight_eq_four c j, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply X.F X.convex_closure X.L]
    ring
  have hmem : ∀ u, s.σ.section_aeval_ratio (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma))
      (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma)) (fun c => (C.G c).map (mapRingHom (algebraMap X.F X.convex_closure)))
      (fun u => (Nf u).map (mapRingHom (algebraMap X.F X.convex_closure))) u ∈
      def_zsmul_submodule X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (s.σ.wt u) := by
    intro u
    rw [C.eval_norm_eq_weighted_monomial u (hN u), ← commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L hu0, ← map_pow, ← map_mul]
    exact (valuation_submodule_change_transcendental X.transcendental hu0).1 (hW u)
  have key := hyperbolic_graph_data.construction_satisfies_properties (k := X.convex_closure) (K := X.L) (σ := s.σ) X.v_rank_eq_g
    (transcendental_implies_valuation_condition X.convex_closure X.L X.transcendental) (s := fun c j => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e (la c) j))
    (fun c => C.affine_open_contains_evaluation_range c) (commutes_with_map_perturbed_var_map_bounds_2 _).symm (commutes_with_map_perturbed_var_map_bounds_3 _).symm
    ((_root_.map_ne_zero _).2 ht) h_n_ne_zero hmem
    (fun P => by simpa only [commutes_with_map_perturbed_var_map_bounds_2, commutes_with_map_perturbed_var_map_bounds_3] using C.covers P) (fun P => C.simple P)
  refine ⟨key.1, fun c => (key.2.1 c).trans (commutes_with_map_perturbed_var_map_bounds_2 _), fun c => (key.2.2 c).trans (commutes_with_map_perturbed_var_map_bounds_3 _)⟩

theorem aeval_monomial_weight_identity {x' : s.σ.constraint_type_map_ring_hom_group → X.convex_closure}
    (hx : hyperbolic_graph_data.evaluation_consistency_structure x' (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma)))
    (hG : ∀ c, hyperbolic_graph_data.eqn_poly x' c = (C.G c).map (mapRingHom (algebraMap X.F X.convex_closure)))
    (hcx : ∀ c, s.σ.eval_at_gamma (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma))
      (hyperbolic_graph_data.eqn_poly x') (hyperbolic_graph_data.num_poly_base x') c = algebraMap X.K X.L (C.eval_at_gamma c))
    (h_smul_eq_2 : ∀ c, s.σ.eval2_at_gamma (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma))
      (hyperbolic_graph_data.eqn_poly x') (hyperbolic_graph_data.num_poly_base x') c = algebraMap X.K X.L (C.eval2_at_gamma c))
    {u : s.σ.poly_degree_bound_structure} {w : X.K} {Nf : X.F[X][Y]} (h_nu_in_lattice : hyperbolic_graph_data.num_poly_base x' u = Nf.map (mapRingHom (algebraMap X.F X.convex_closure)))
    (hN : X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (C.eval_at_gamma s.σ.base_point_of_sigma) (C.eval2_at_gamma s.σ.base_point_of_sigma) (C.G s.σ.base_point_of_sigma) (s.σ.wt u) w Nf)
    (c : s.σ.Γ) {M : X.F[X][Y]} (hM : hyperbolic_graph_data.index_zero_index_type_constructors_3 x' c u = M.map (mapRingHom (algebraMap X.F X.convex_closure))) :
    aevalAeval (C.eval_at_gamma c) (C.eval2_at_gamma c) M * dual_derivation X.F X.x (C.eval_at_gamma c) ^ s.σ.wt u =
      w * C.jensen_bihomomorphism c ^ (s.σ.wt u * s.σ.degree_param_map_ring_hom_group) := by
  have hns : s.σ.section_aeval_ratio (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma))
      (algebraMap X.K X.L (C.eval2_at_gamma s.σ.base_point_of_sigma)) (hyperbolic_graph_data.eqn_poly x') (hyperbolic_graph_data.num_poly_base x') u =
      algebraMap X.K X.L w *
        dual_derivation X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L X.x) ^ s.σ.wt u := by
    simp only [hyperbolic_graph_data.section_aeval_ratio, hyperbolic_graph_data.specialized_aeval_ratio]
    rw [h_nu_in_lattice, hG]
    exact C.evaluation_identity_under_extension _ hN
  have h := hx.aeval_derivative_power_identity c u
  rw [hns, hcx, h_smul_eq_2, hM, hG, derivative_map, aeval_commutes_with_algebra_map_perturbed_var_map_bounds, aeval_commutes_with_algebra_map_perturbed_var_map_bounds] at h
  have hx0 := transcendental_implies_valuation_condition X.convex_closure X.L X.transcendental
  have hξ := transcendental_implies_valuation_condition X.convex_closure X.L (C.transcendental_element_perturbed_var_map_bounds s.σ.base_point_of_sigma)
  rw [tangent_vector_chain_rule hξ hx0 (algebraMap X.K X.L (C.eval_at_gamma c)),
    ← commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L X.transcendental (C.eval_at_gamma c)] at h
  have hδ : dual_derivation X.convex_closure (algebraMap X.K X.L (C.eval_at_gamma s.σ.base_point_of_sigma)) (algebraMap X.K X.L X.x) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (C.derivative_inverse_identity s.σ.base_point_of_sigma)
  refine (algebraMap X.K X.L).injective ?_
  simp only [map_mul, map_pow]
  refine mul_left_cancel₀ (pow_ne_zero (s.σ.wt u) hδ) ?_
  linear_combination (-1 : X.L) * h

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
