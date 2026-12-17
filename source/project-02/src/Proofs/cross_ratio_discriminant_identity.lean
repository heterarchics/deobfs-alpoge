module
public import Proofs.frame_polynomial_bounds
public import Proofs.field_adjoin_transcendence
public import Proofs.symplectic_eval_compat

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure.ring_aut_extension_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (basis_count_formula s.σ.g d) → X.K} {C : global_covering_structure la X e} {f : fiber_index_type s.σ.g → X.K} {b : coefficient_data s X.F}
  (h : C.ring_aut_extension_structure f b) (sc : extended_fiber_index s.σ.g → X.F) (η : s.extended_vertex_type)
include h

theorem b_eq_at_q {q : gowers_sphere_energy_bounds (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) : b.ratio_def q = tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple C.a q := by
  rw [coefficient_data.b_eq_at_q h.cone_membership_from_bound.branch hq, h.value]

private theorem triple_property_at_eta :
    transcendental_pair_structure (C.eval_at_gamma (s.vertex_projection η)) (C.eval2_at_gamma (s.vertex_projection η)) (b.eqn_poly (s.vertex_projection η)) := by
  rw [h.eqn_poly]
  exact (C.affine_open_contains_evaluation_range _).poly_c_g_satisfies_condition

theorem poly_c_g_satisfies_condition : transcendental_pair_structure (C.eval_at_gamma (s.vertex_projection η)) (C.eval2_at_gamma (s.vertex_projection η)) (b.build_frame sc η).G :=
  h.triple_property_at_eta η

theorem sigma_action_property : (b.build_frame sc η).good_pair_condition_lattice_auxiliary_polynomial s.σ.degree_param_map_ring_hom_group (s.weight_map_extended_vertex_fiber_types η) :=
  coefficient_data.scaled_branch_condition h.cone_membership_from_bound.branch sc η

theorem denom_ne_zero_2 : (b.build_frame sc η).D ≠ 0 := by
  intro h0
  have h1 := h.cone_membership_from_bound.nonzero η
  change b.denom η = 0 at h0
  rw [product_coeff_one, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

private theorem aeval_of_s_eq_c : aeval (C.eval_at_gamma (s.vertex_projection η)) (b.shifted_branch_polynomial η) = C.eta_map η := by
  rcases η with c | v
  · simp [coefficient_data.shifted_branch_polynomial, coefficient_data.branch_inverse_value, coefficient_data.branch_polynomial_map, coefficient_data.sequence_term, global_covering_structure.eta_map,
      graph_data_with_weight_condition.vertex_projection]
  · rw [coefficient_data.aeval_inr_partial_fraction h.cone_membership_from_bound.branch, h.poly, h.value]
    rfl

theorem of_s_eq_c : (b.build_frame sc η).mv_polynomial_var_image (C.eval_at_gamma (s.vertex_projection η)) = C.eta_map η :=
  h.aeval_of_s_eq_c η

private theorem double_aeval_identity :
    aevalAeval (C.eval_at_gamma (s.vertex_projection η)) (C.eval2_at_gamma (s.vertex_projection η)) (b.auxiliary_polynomial_pair η) = C.zeta_map η := by
  rcases η with c | v
  · simp only [coefficient_data.auxiliary_polynomial_pair, map_pow, global_covering_structure.zeta_map, global_covering_structure.jensen_bihomomorphism, graph_data_with_weight_condition.vertex_projection, Sum.elim_inl,
      id, h.eqn_poly]
  · rw [coefficient_data.aevalAeval_inr_composition, coefficient_data.eq_ring_homomorphism_compatibility_3 h.cone_membership_from_bound.branch, h.value,
      h.aeval_of_s_eq_c]
    rfl

theorem eq_sum_products (c : extended_fiber_index s.σ.g) :
    (b.build_frame sc η).gen_element_of_index_schanuel_main_existence (C.eval_at_gamma (s.vertex_projection η)) (C.eval2_at_gamma (s.vertex_projection η)) c = sc c • C.scalar_family_evaluation f η c := by
  rcases c with i | _ | _
  · have hx := h.triple_property_at_eta η
    have hG : aevalAeval (C.eval_at_gamma (s.vertex_projection η)) (C.eval2_at_gamma (s.vertex_projection η))
        (derivative (b.eqn_poly (s.vertex_projection η))) ≠ 0 := by
      have hm := C.frame_scalar_nonzero (.inl (s.vertex_projection η))
      simp only [global_covering_structure.zeta_map, global_covering_structure.jensen_bihomomorphism] at hm
      rw [h.eqn_poly]
      exact ne_zero_pow (by have := hyperbolic_graph_data.sigma_field_degree_at_least_eight s.σ; omega) hm
    have hnum := h.index_zero_index_type_constructors_3 (s.vertex_projection η) i
    simp only [global_covering_structure.jensen_bihomomorphism, ← h.eqn_poly] at hnum
    have key := h.cone_membership_from_bound.derivation_power_identity_ring_homomorphism_compatibility (sc := sc) hx hG (dual_derivation X.F X.x) i hnum
    rw [h.aeval_of_s_eq_c, h.double_aeval_identity] at key
    obtain ⟨-, hinv⟩ := C.frame_valuation_at_x η
    have hw : (dual_derivation X.F (C.eta_map η) X.x * dual_derivation X.F X.x (C.eta_map η)) ^ i.1.1 = 1 := by
      rw [hinv, one_pow]
    simp only [global_covering_structure.scalar_family_evaluation, Frame.triv, global_covering_structure.build_frame, LinearMap.mulRight_apply, Algebra.smul_def]
    linear_combination
      (-(b.build_frame sc η).gen_element_of_index_schanuel_main_existence (C.eval_at_gamma (s.vertex_projection η)) (C.eval2_at_gamma (s.vertex_projection η)) (.inl i)) * hw +
        dual_derivation X.F (C.eta_map η) X.x ^ i.1.1 * key
  · rw [coefficient_data.inr_false_formula, Algebra.smul_def]
    rfl
  · rw [coefficient_data.inr_true_formula, h.double_aeval_identity, Algebra.smul_def]
    rfl

end global_covering_structure.ring_aut_extension_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
