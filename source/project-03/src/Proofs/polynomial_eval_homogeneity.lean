module
public import Proofs.eval_divisibility_vanishing
public import Proofs.aeval_ratio_section
public import Proofs.valuation_linear_recurrence
public import Proofs.valuation_unit_condition

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K] {σ : hyperbolic_graph_data} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.poly_degree_bound_structure → k[X][Y]}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem eval_homogeneity_scaling (d : ℕ) (q : k[X][Y]) (a b c t : K) (ht : t ≠ 0) :
    poly_homogeneous_eval d q (a / t) (b / t) (c / t) = poly_homogeneous_eval d q a b c / t ^ d := by
  simp only [poly_homogeneous_eval, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have e : t ^ d = t ^ i * t ^ j * t ^ (d - i - j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hi
    omega
  rw [e, div_pow, div_pow, div_pow]
  field_simp

namespace hyperbolic_graph_data

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem extended_polynomial_valuation_conditions.core_evaluation_step (h : σ.extended_polynomial_valuation_conditions ξ υ G N) : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N := by
  refine ⟨fun c => (h.adjoin_subalgebra c).half_module.monic, h.natDegree_eq, fun c => ?_, fun c => (h.adjoin_subalgebra c).ne_zero_of_equiv.1,
    fun c => (h.adjoin_subalgebra c).half_module, fun c => (h.adjoin_subalgebra c).coordinate_field_transcendental_separable, h.eval_at_gamma_eq, h.eval2_at_gamma_eq⟩
  have := (h.adjoin_subalgebra c).poly_degree_le_2
  rwa [h.natDegree_eq c] at this

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem good_polynomial_conditions_map_ring_hom_group.consequences_map_ring_hom_group (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) :
    transcendental_pair_structure ξ υ (G σ.base_point_of_sigma) ∧ dual_separation_condition k ξ ∧ aevalAeval ξ υ (derivative (G σ.base_point_of_sigma)) ≠ 0 := by
  have hp := h.half_module σ.base_point_of_sigma
  have hs := h.coordinate_field_transcendental_separable σ.base_point_of_sigma
  rw [h.eval_at_gamma_eq, h.eval2_at_gamma_eq] at hp
  rw [h.eval_at_gamma_eq] at hs
  exact ⟨hp, hs, hp.minimal_poly_derivative_nonzero_iff.2 hs⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem good_polynomial_conditions_map_ring_hom_group.base_evaluation_nonzero (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (N (σ.s c 0)) ≠ 0 := by
  intro e
  apply h.ne_zero c
  simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power, e, zero_div]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem good_polynomial_conditions_map_ring_hom_group.ratio_evaluation_identity (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    σ.triple_section_aeval_ratio ξ υ G N c j / σ.triple_section_aeval_ratio ξ υ G N c 0 * aevalAeval ξ υ (N (σ.s c 0)) =
      aevalAeval ξ υ (N (σ.s c j)) := by
  have h1 := h.consequences_map_ring_hom_group.2.2
  have h2 := h.base_evaluation_nonzero c
  simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power]
  field_simp

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem good_polynomial_conditions_map_ring_hom_group.first_component_evaluation_identity (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) :
    σ.eval_at_gamma ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 1)) :=
  h.ratio_evaluation_identity c 1

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem good_polynomial_conditions_map_ring_hom_group.second_component_evaluation_identity (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) :
    σ.eval2_at_gamma ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 2)) :=
  h.ratio_evaluation_identity c 2

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem good_polynomial_conditions_map_ring_hom_group.power_derivative_evaluation_identity (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.aux_poly G N c) = aevalAeval ξ υ (N (σ.s c 0)) ^ (σ.degree_param_map_ring_hom_group - 1) *
      aevalAeval (σ.eval_at_gamma ξ υ G N c) (σ.eval2_at_gamma ξ υ G N c) (derivative (G c)) :=
  eval_sigma_transform (h.first_component_evaluation_identity c) (h.second_component_evaluation_identity c) (h.poly_degree_le_2 c).bounded_poly_derivative

private theorem good_polynomial_conditions_map_ring_hom_group.derivative_squared_evaluation_identity (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.cover_poly G N c) = aevalAeval ξ υ (derivative (G σ.base_point_of_sigma)) *
      aevalAeval ξ υ (N (σ.s c 0)) ^ 2 * dual_derivation k ξ (σ.eval_at_gamma ξ υ G N c) := by
  obtain ⟨hp, hξ, -⟩ := h.consequences_map_ring_hom_group
  have hD : ∀ u, aevalAeval ξ υ (binary_op (G σ.base_point_of_sigma) u) =
      aevalAeval ξ υ (derivative (G σ.base_point_of_sigma)) * dual_derivation k ξ (aevalAeval ξ υ u) := fun u => by
    have := wronskian_bivariate_evaluation_identity_under_vanishing (dual_derivation k ξ) hp.aeval_eq_zero u
    rwa [differential_at_tangent_vector_of_unit hξ, mul_one] at this
  have ha := h.first_component_evaluation_identity c
  have hx := congrArg (dual_derivation k ξ) ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hx
  simp only [cover_poly, ternary_op, map_sub, map_mul, hD]
  linear_combination (-(aevalAeval ξ υ (derivative (G σ.base_point_of_sigma)) * aevalAeval ξ υ (N (σ.s c 0)))) * hx +
    (aevalAeval ξ υ (derivative (G σ.base_point_of_sigma)) * dual_derivation k ξ (aevalAeval ξ υ (N (σ.s c 0)))) * ha

private theorem dimension_decomposition_map_ring_hom_group (σ : hyperbolic_graph_data) : σ.degree_param_map_ring_hom_group = (σ.degree_param_map_ring_hom_group - 1) + 1 := by
  have := σ.two_le
  unfold degree_param_map_ring_hom_group
  omega

theorem good_polynomial_conditions_map_ring_hom_group.evaluation_equivalence (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) {w : ℕ} (u : k[X][Y]) {u' : k[X][Y]}
    (hu' : poly_degree_le (w * σ.degree_param_map_ring_hom_group ^ 2) u') :
    σ.transition_divisibility G N c w u u' ↔ σ.specialized_aeval_ratio ξ υ G w u = σ.evaluate_polynomial_at_point ξ υ G N c w u' := by
  obtain ⟨hp, -, hy0⟩ := h.consequences_map_ring_hom_group
  have hd := h.base_evaluation_nonzero c
  have hgy : aevalAeval (σ.eval_at_gamma ξ υ G N c) (σ.eval2_at_gamma ξ υ G N c) (derivative (G c)) ≠ 0 :=
    (h.half_module c).minimal_poly_derivative_nonzero_iff.2 (h.coordinate_field_transcendental_separable c)
  rw [transition_divisibility, ← hp.dual_vanishing_equivalence, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, h.power_derivative_evaluation_identity c, h.derivative_squared_evaluation_identity c,
    eval_sigma_transform (h.first_component_evaluation_identity c) (h.second_component_evaluation_identity c) hu', specialized_aeval_ratio, evaluate_polynomial_at_point, aeval_ratio_derivative_power]
  obtain ⟨m, hm⟩ : ∃ m, σ.degree_param_map_ring_hom_group = m + 1 := ⟨_, σ.dimension_decomposition_map_ring_hom_group⟩
  rw [hm, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hy0) (pow_ne_zero _ hgy)]
  refine Iff.trans ?_ (mul_right_inj' (pow_ne_zero (w * ((m + 1) ^ 2 + 2)) hd))
  constructor <;> intro H <;> linear_combination H

theorem good_polynomial_conditions_map_ring_hom_group.base_evaluation_equality (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (w : ℕ) (u : k[X][Y]) :
    σ.evaluate_polynomial_at_point ξ υ G N σ.base_point_of_sigma w u = σ.specialized_aeval_ratio ξ υ G w u := by
  rw [evaluate_polynomial_at_point, h.eval_at_gamma_eq, h.eval2_at_gamma_eq, differential_at_tangent_vector_of_unit h.consequences_map_ring_hom_group.2.1, one_pow, mul_one]

theorem good_polynomial_conditions_map_ring_hom_group.valuation_exp_scaling (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) {c : σ.Γ} {P : place_type_measure_minkowski_constructions k K}
    (hP : σ.is_special_point_at_galois_element ξ υ G N c P) (w : ℕ) (u : k[X][Y]) :
    P.1 (σ.evaluate_polynomial_at_point ξ υ G N c w u) =
      P.1 (aevalAeval (σ.eval_at_gamma ξ υ G N c) (σ.eval2_at_gamma ξ υ G N c) u) * WithZero.exp (((w : ℤ) • finsupp_valuation k ξ) P) := by
  obtain ⟨-, hξ, -⟩ := h.consequences_map_ring_hom_group
  have hxc := h.coordinate_field_transcendental_separable c
  have hD : dual_derivation k ξ (σ.eval_at_gamma ξ υ G N c) ≠ 0 := (tangent_vector_iff_differential_nonzero hξ).1 hxc
  have h0 : valuation_via_derivation k (σ.eval_at_gamma ξ υ G N c) P = 0 :=
    valuation_derivative_bound_linear_recurrence_and_polynomial_bounds.implies_zero_linear_recurrence_and_polynomial_bounds hP (h.monic c) (h.half_module c).aeval_eq_zero (h.half_module c).adjoin_conjugate_ranges_is_top
  have log_height_division_bound := congrArg (fun D : derivation_structure_standard_etale_charts k K => D P) (additive_char_p_frobenius_coefficients_2 hξ hxc)
  simp only [Finsupp.add_apply, valuation_of_element, eq_char_p_frobenius_coefficients hxc, h0] at log_height_division_bound
  have boolean_component_weight : P.1 (dual_derivation k ξ (σ.eval_at_gamma ξ υ G N c)) = WithZero.exp (finsupp_valuation k ξ P) := by
    rw [place_type_measure_minkowski_constructions.v_as_polynomial_in_V P hD]
    congr 1
    omega
  obtain ⟨-, hP2⟩ := id hP
  rw [evaluate_polynomial_at_point, aeval_ratio_derivative_power, map_mul, map_div₀, map_pow, map_pow, hP2, one_pow, div_one, boolean_component_weight,
    Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem good_polynomial_conditions_map_ring_hom_group.eval_membership_under_cover (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N)
    (hcov : ∀ P : place_type_measure_minkowski_constructions k K, σ.is_special_point_at_galois_element ξ υ G N (σ.base 0) P ∨ σ.is_special_point_at_galois_element ξ υ G N (σ.base 1) P) {w : ℕ}
    {u u' : k[X][Y]} (hu : σ.specialized_aeval_ratio ξ υ G w u = σ.evaluate_polynomial_at_point ξ υ G N (σ.base 1) w u') :
    σ.specialized_aeval_ratio ξ υ G w u ∈ def_zsmul_submodule k ξ w := by
  rw [def_zsmul_submodule, mem_bounded_iff_valuation_bound]
  intro P
  have key : ∀ c, σ.is_special_point_at_galois_element ξ υ G N c P → ∀ v,
      P.1 (σ.evaluate_polynomial_at_point ξ υ G N c w v) ≤ WithZero.exp (((w : ℤ) • finsupp_valuation k ξ) P) := by
    intro c hc v
    rw [h.valuation_exp_scaling hc]
    obtain ⟨hx1, -⟩ := id hc
    have hy1 := valuation_y_bound_from_monic_poly P (h.monic c) (h.half_module c).aeval_eq_zero hx1
    exact mul_le_of_le_one_left' (valuation_le_one_on_aevalAeval P hx1 hy1 v)
  rcases hcov P with hc | hc
  · rw [← h.base_evaluation_equality]
    exact key _ hc u
  · rw [hu]
    exact key _ hc u'

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem good_polynomial_conditions_map_ring_hom_group.eval_degree_four_identity (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) :
    σ.specialized_aeval_ratio ξ υ G (4 * σ.degree_param_map_ring_hom_group) (N (σ.s c 0) * σ.aux_poly G N c) =
      scaled_derivative_evaluation (σ.triple_section_aeval_ratio ξ υ G N c) (G c) := by
  have hy0 := h.consequences_map_ring_hom_group.2.2
  rw [scaled_derivative_evaluation, h.natDegree_eq c, specialized_aeval_ratio, aeval_ratio_derivative_power, map_mul, h.power_derivative_evaluation_identity c]
  simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power]
  obtain ⟨m, hm⟩ : ∃ m, σ.degree_param_map_ring_hom_group = m + 1 := ⟨_, σ.dimension_decomposition_map_ring_hom_group⟩
  rw [hm, Nat.add_sub_cancel, div_pow, ← pow_mul]
  ring

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem good_polynomial_conditions_map_ring_hom_group.eval_degree_four_times_d (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (c : σ.Γ) (d : ℕ) (q : k[X][Y]) :
    σ.specialized_aeval_ratio ξ υ G (4 * d) (σ.transition_poly N c d q) =
      poly_homogeneous_eval d q (σ.triple_section_aeval_ratio ξ υ G N c 0) (σ.triple_section_aeval_ratio ξ υ G N c 1) (σ.triple_section_aeval_ratio ξ υ G N c 2) := by
  have hy0 := h.consequences_map_ring_hom_group.2.2
  simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power, transition_poly, aeval_triple_commutes_alg_hom]
  rw [eval_homogeneity_scaling _ _ _ _ _ _ (pow_ne_zero _ hy0), ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem eval_congr_on_successors {N' : σ.poly_degree_bound_structure → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j)) :
    σ.triple_section_aeval_ratio ξ υ G N' = σ.triple_section_aeval_ratio ξ υ G N := by
  funext c j
  simp only [triple_section_aeval_ratio, hN]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem extended_polynomial_valuation_conditions.congr (h : σ.extended_polynomial_valuation_conditions ξ υ G N) {N' : σ.poly_degree_bound_structure → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j))
    (hmem : ∀ s, σ.section_aeval_ratio ξ υ G N' s ∈ def_zsmul_submodule k ξ (σ.wt s)) : σ.extended_polynomial_valuation_conditions ξ υ G N' := by
  have e : σ.triple_section_aeval_ratio ξ υ G N' = σ.triple_section_aeval_ratio ξ υ G N := eval_congr_on_successors hN
  refine ⟨h.different_exponent_formula, h.natDegree_eq, fun c => ?_, ?_, ?_, hmem, fun P => ?_, h.valuation_extension_implies_opaque_prop⟩
  · rw [e]
    exact h.adjoin_subalgebra c
  · simp only [eval_at_gamma, e]
    exact h.eval_at_gamma_eq
  · simp only [eval2_at_gamma, e]
    exact h.eval2_at_gamma_eq
  · simp only [is_special_point_at_galois_element, eval_at_gamma, eval2_at_gamma, e]
    exact h.cover P

end hyperbolic_graph_data

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem eval_mul_decomposition (x y : K) (G : k[X][Y]) (n w w' : ℕ) (u u' : k[X][Y]) :
    aeval_ratio_derivative_power x y G n (w + w') (u * u') = aeval_ratio_derivative_power x y G n w u * aeval_ratio_derivative_power x y G n w' u' := by
  rw [aeval_ratio_derivative_power, aeval_ratio_derivative_power, aeval_ratio_derivative_power, map_mul, add_mul, pow_add, mul_div_mul_comm]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem eval_pow_decomposition (x y : K) (G : k[X][Y]) (n w m : ℕ) (u : k[X][Y]) :
    aeval_ratio_derivative_power x y G n (m * w) (u ^ m) = aeval_ratio_derivative_power x y G n w u ^ m := by
  rw [aeval_ratio_derivative_power, aeval_ratio_derivative_power, map_pow, div_pow, ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem eval_linear_combination_linear_recurrence_and_polynomial_bounds {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (t : α → k)
    (u : α → k[X][Y]) : aeval_ratio_derivative_power x y G n w (∑ a ∈ s, t a • u a) = ∑ a ∈ s, t a • aeval_ratio_derivative_power x y G n w (u a) := by
  simp only [aeval_ratio_derivative_power, map_sum, map_smul, Finset.sum_div, smul_div_assoc]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
theorem transcendental_pair_structure.eval_eq_iff_divisibility {x y : K} {G : k[X][Y]} (h : transcendental_pair_structure x y G) (hx : dual_separation_condition k x)
    (n w : ℕ) (u u' : k[X][Y]) : aeval_ratio_derivative_power x y G n w u = aeval_ratio_derivative_power x y G n w u' ↔ G ∣ u - u' := by
  have hy := h.minimal_poly_derivative_nonzero_iff.2 hx
  rw [aeval_ratio_derivative_power, aeval_ratio_derivative_power, div_left_inj' (pow_ne_zero _ hy), ← sub_eq_zero, ← map_sub, h.dual_vanishing_equivalence]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
