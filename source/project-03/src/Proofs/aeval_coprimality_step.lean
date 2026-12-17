module
public import Proofs.polynomial_eval_homogeneity
public import Proofs.monic_irreducible_transcendental

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K] {σ : hyperbolic_graph_data} {ξ υ : K}
  {x : σ.constraint_type_map_ring_hom_group → k}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem aeval_aeval_in_adjoin (u v : K) (q : k[X][Y]) : aevalAeval u v q ∈ adjoin k {u, v} := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine mul_mem ?_ (pow_mem (subset_adjoin _ _ (by simp)) n)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial m a =>
      rw [aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (subset_adjoin _ _ (by simp)) m)

namespace hyperbolic_graph_data

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem step_formula_with_derivative_power (c : σ.Γ) (j : Fin 3) :
    σ.triple_section_aeval_ratio ξ υ (eqn_poly x) (num_poly_base x) c j =
      aevalAeval ξ υ (num_poly_base x (σ.s c j)) /
        aevalAeval ξ υ (derivative (eqn_poly_base x)) ^ (4 * σ.degree_param_map_ring_hom_group) :=
  rfl

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem ratio_formula_one (hy : aevalAeval ξ υ (derivative (eqn_poly_base x)) ≠ 0) (c : σ.Γ) :
    σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c =
      aevalAeval ξ υ (num_poly_base x (σ.s c 1)) / aevalAeval ξ υ (num_poly_base x (σ.s c 0)) := by
  rw [eval_at_gamma, ratio_first_second, step_formula_with_derivative_power, step_formula_with_derivative_power, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem ratio_formula_two (hy : aevalAeval ξ υ (derivative (eqn_poly_base x)) ≠ 0) (c : σ.Γ) :
    σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c =
      aevalAeval ξ υ (num_poly_base x (σ.s c 2)) / aevalAeval ξ υ (num_poly_base x (σ.s c 0)) := by
  rw [eval2_at_gamma, ratio_first_third, step_formula_with_derivative_power, step_formula_with_derivative_power, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem Core.core_nonvanishing_map_ring_hom_group (h : Core x) (hc : transcendental_pair_structure ξ υ (eqn_poly_base x)) (c : σ.Γ) :
    aevalAeval ξ υ (num_poly_base x (σ.s c 0)) ≠ 0 ∧
      aevalAeval ξ υ (σ.aux_poly (eqn_poly x) (num_poly_base x) c) ≠ 0 := by
  rw [← mul_ne_zero_iff, ← map_mul, Ne, hc.dual_vanishing_equivalence]
  intro hdvd
  have h1 := dual_basis_condition_linear_recurrence_and_polynomial_bounds.interpolation_mod_monic_unique (poly_c_is_monic x σ.base_point_of_sigma) (h.nonzero c) (c := fun _ => 1)
    (by simpa using hdvd)
  exact one_ne_zero (congrFun h1 ())

private theorem Core.core_preserves_coprimality (h : Core x) (hk : char_not_divides_up_to_c k σ.degree_param_map_ring_hom_group)
    (hc : transcendental_pair_structure ξ υ (eqn_poly_base x)) (hsep : dual_separation_condition k ξ)
    (hy : aevalAeval ξ υ (derivative (eqn_poly_base x)) ≠ 0) (c : σ.Γ) :
    transcendental_pair_structure (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) (σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c)
        (eqn_poly x c) ∧ dual_separation_condition k (σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c) := by
  set u := σ.eval_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c with h_u_exists_2
  set v := σ.eval2_at_gamma ξ υ (eqn_poly x) (num_poly_base x) c with h_composed_bound
  obtain ⟨hd, hp⟩ := h.core_nonvanishing_map_ring_hom_group hc c
  have hu : u * aevalAeval ξ υ (num_poly_base x (σ.s c 0)) = aevalAeval ξ υ (num_poly_base x (σ.s c 1)) := by
    rw [h_u_exists_2, ratio_formula_one hy, div_mul_cancel₀ _ hd]
  have boolean_component_weight : v * aevalAeval ξ υ (num_poly_base x (σ.s c 0)) = aevalAeval ξ υ (num_poly_base x (σ.s c 2)) := by
    rw [h_composed_bound, ratio_formula_two hy, div_mul_cancel₀ _ hd]
  obtain ⟨h0, -, -, κ, hκ, hN⟩ := h.core_main_result_map_ring_hom_group hc.aeval_eq_zero hu boolean_component_weight hd.isUnit hp.isUnit
  obtain ⟨κ', hκ', hT⟩ := main_existence_kappa (G := eqn_poly x) (N := num_poly_base x) hc.aeval_eq_zero hu boolean_component_weight
    hd.isUnit hp.isUnit
  have hW : aevalAeval ξ υ (σ.cover_poly (eqn_poly x) (num_poly_base x) c) ≠ 0 := by
    intro hw
    have h_nonneg_expression : κ' = 0 := by
      rw [hw, zero_mul, mul_zero] at hκ'
      exact (mul_eq_zero.1 hκ').resolve_right (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hp))
    refine hd ?_
    rw [hT _ _ _ (poly_cs_degree_le x c _) (h.transition c (σ.s c 0)), h_nonneg_expression,
      zero_pow (σ.conditional_weight_pos _).ne', mul_zero]
  set δ := dual_derivation k ξ
  have h1 := wronskian_bivariate_evaluation_identity_under_vanishing δ hc.aeval_eq_zero (num_poly_base x (σ.s c 1))
  have k_nonneg := wronskian_bivariate_evaluation_identity_under_vanishing δ hc.aeval_eq_zero (num_poly_base x (σ.s c 0))
  rw [differential_at_tangent_vector_of_unit hsep, mul_one] at h1 k_nonneg
  have hl := congrArg δ hu
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  have h_unique : aevalAeval ξ υ (σ.cover_poly (eqn_poly x) (num_poly_base x) c) =
      aevalAeval ξ υ (derivative (eqn_poly_base x)) * (aevalAeval ξ υ (num_poly_base x (σ.s c 0)) ^ 2 * δ u) := by
    simp only [cover_poly, ternary_op, map_sub, map_mul]
    rw [h1, k_nonneg]
    linear_combination (aevalAeval ξ υ (num_poly_base x (σ.s c 0)) * aevalAeval ξ υ (derivative (eqn_poly_base x))) *
      hl.symm + (aevalAeval ξ υ (derivative (eqn_poly_base x)) * δ (aevalAeval ξ υ (num_poly_base x (σ.s c 0)))) * hu
  have hδ : δ u ≠ 0 := fun h' => hW (by rw [h_unique, h', mul_zero, mul_zero])
  have transcendence_basis_implies_intermediate_field_generation : dual_separation_condition k u := (tangent_vector_iff_differential_nonzero hsep).2 hδ
  have h_ratio_in_oval : ∀ j : Fin 3, aevalAeval ξ υ (num_poly_base x (σ.s σ.base_point_of_sigma j)) /
      aevalAeval ξ υ (num_poly_base x (σ.s σ.base_point_of_sigma 0)) ∈ adjoin k {u, v} := by
    intro j
    rw [hN, hN, σ.weight_eq_four, σ.weight_eq_four, mul_div_mul_right _ _ (pow_ne_zero _ hκ.ne_zero)]
    exact div_mem (aeval_aeval_in_adjoin u v _) (aeval_aeval_in_adjoin u v _)
  have moller_character_formula := (h.core_nonvanishing_map_ring_hom_group hc σ.base_point_of_sigma).1
  have hξ : ξ = aevalAeval ξ υ (num_poly_base x (σ.s σ.base_point_of_sigma 1)) /
      aevalAeval ξ υ (num_poly_base x (σ.s σ.base_point_of_sigma 0)) := by
    have := hc.dual_vanishing_equivalence.2 h.mapped_w_divisibility
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ moller_character_formula]
  have ratio_eq_first_third : υ = aevalAeval ξ υ (num_poly_base x (σ.s σ.base_point_of_sigma 2)) /
      aevalAeval ξ υ (num_poly_base x (σ.s σ.base_point_of_sigma 0)) := by
    have := hc.dual_vanishing_equivalence.2 h.scale_by_five_modulus
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ moller_character_formula]
  have htop : adjoin k {u, v} = ⊤ := by
    refine top_le_iff.1 (hc.adjoin_conjugate_ranges_is_top ▸ adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · exact (congrArg (· ∈ adjoin k {u, v}) hξ).mpr (h_ratio_in_oval 1)
    · exact (congrArg (· ∈ adjoin k {u, v}) ratio_eq_first_third).mpr (h_ratio_in_oval 2)
  exact ⟨irreducible_monic_implies_minimal_poly transcendence_basis_implies_intermediate_field_generation.1 (poly_c_is_monic x c) h0 htop
    (monic_irreducible_maps_to_ratfunc_irreducible (poly_c_is_monic x c) (h.irreducible hk c)), transcendence_basis_implies_intermediate_field_generation⟩

theorem Core.core_evaluation_step (h : Core x) (hk : char_not_divides_up_to_c k σ.degree_param_map_ring_hom_group) (hc : transcendental_pair_structure ξ υ (eqn_poly_base x)) :
    σ.good_polynomial_conditions_map_ring_hom_group ξ υ (eqn_poly x) (num_poly_base x) := by
  have hn : (finrank k⟮ξ⟯ K : k) ≠ 0 := by
    rw [← hc.natDegree_eq, poly_c_nat_degree]
    exact hk _ (by have := sigma_field_degree_at_least_eight σ; omega) le_rfl
  have hsep : dual_separation_condition k ξ := finite_dim_implies_predicate hc.transcendental hc.adjoin_conjugate_ranges_is_top hn
  have hy := hc.minimal_poly_derivative_nonzero_iff.2 hsep
  have moller_character_formula := (h.core_nonvanishing_map_ring_hom_group hc σ.base_point_of_sigma).1
  refine ⟨poly_c_is_monic x, poly_c_nat_degree x, poly_c_degree_le x, fun c => ?_,
    fun c => (h.core_preserves_coprimality hk hc hsep hy c).1, fun c => (h.core_preserves_coprimality hk hc hsep hy c).2, ?_, ?_⟩
  · rw [step_formula_with_derivative_power]
    exact div_ne_zero (h.core_nonvanishing_map_ring_hom_group hc c).1 (pow_ne_zero _ hy)
  · have := hc.dual_vanishing_equivalence.2 h.mapped_w_divisibility
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [ratio_formula_one hy, this, mul_div_cancel_right₀ _ moller_character_formula]
  · have := hc.dual_vanishing_equivalence.2 h.scale_by_five_modulus
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [ratio_formula_two hy, this, mul_div_cancel_right₀ _ moller_character_formula]

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
