import Proofs.cell_decomposition_bound
import Proofs.bounded_analytic_approx
import Proofs.vanishing_bound_witnesses

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_approximation_properties_2
open almost_complex_lattice_automorphic gl_scaling_invariance Matrix Metric lie_adjugation_intertwining lie_adjugation_intertwining.analytic_with_poly_derivatives
local notation "C_times_X_plus_n2" => (Polynomial.X : Polynomial ℕ)

theorem exists_bounded_index {R a k c₁ c₂ : ℕ} (f_preserves_bound : growth_param_conditions R) (le_H_plus_one_times_pi : F.gram_matrix_determinant) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (c : group_action_analytic_solution.chart_data_structure D) (st : extract_witness_from_existential_bounded_field_degree_framework (fun _ : True => extend_negative_coefficient c) k)
    (wronskian_growth_bound : extract_witness_from_exists_bounded_complexity_and_field_extension (fun h : main_claim_30 => basis_decomposition_with_bounds (D := D) h) c₁ c₂) (_ : c₁ ≤ R) (_ : c₂ ≤ R) (pr : matrix_entry_bound_bounded_approximation_properties_2_2 D R) (perm_cond_apply : diophantine_approximation_and_covering.analytic_chart_bound a R C)
    (tuple_x : coordinate_integrality ℂ a c.B) (y0_in_domain_X : ‖D.y₀‖ ≤ a) : ∃ k₁ ≤ A 30 R, 1 ≤ k₁ ∧ number_field_height_bounds_2 C k k₁ R := by
  have : R ≤ R := le_rfl
  have pair_relation_def : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) f_preserves_bound)
  obtain ⟨e, e1, he⟩ := aeval_exponent_bound (((C_times_X_plus_n2 * (R * (1 + R * (1 + C_times_X_plus_n2))) ^ R + 1 + 3) ^ c₁ + 2) ^ c₂ +
    (C_times_X_plus_n2 * (R * (1 + R * (1 + C_times_X_plus_n2))) ^ R + 1 + 3) ^ c₁ + (1 + R * (1 + C_times_X_plus_n2)) + R * (C_times_X_plus_n2 + R))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e + 1, gl_scaling_invariance.ad f_preserves_bound (e1.trans (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound)) (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)), e.succ_pos, fun y V B X cancellation_mod_three o d span_of_pair fast_growth_property dp => ?_⟩
  replace he := (he X span_of_pair).trans (pow_le_pow_right₀ (by linarith) (e.le_add_right 1))
  generalize X ^ (e + 1) = Z at he ⊢
  obtain ⟨v, v2⟩ := ((le_H_plus_one_times_pi D V y o).2.1 B).1 d
  obtain ⟨K, v1, s0⟩ : ∃ K : ℕ, (∀ i j, |(v i j : ℝ)| ≤ K) ∧ K ≤ X * (R * (1 + R * (1 + X))) ^ R + 1 :=
    ⟨_, fun i j => (pr V y B v o v2 i j).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (mul_nonneg B.cast_nonneg diophantine_approximation_and_covering.tower_positive_diophantine_approximation_and_covering.le)).le.trans (by
      unfold diophantine_approximation_and_covering.filter_add_step; gcongr)⟩
  obtain ⟨n, t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := wronskian_growth_bound V y K o (bounded_lattice_predicate o d.1 (fun i j => by exact_mod_cast v1 i j) v2.2)
  generalize X * (R * (1 + R * (1 + X))) ^ R + 1 = P at s0 he
  have s1 : (((K + 3) ^ c₁ : ℕ) : ℝ) ≤ (P + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((P + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have iterated_ack_right_bound : 0 ≤ R * (X + R) := mul_nonneg pair_relation_def.le (by linarith)
  have e6_weight_finset := norm_nonneg y
  have e7_weight_finset : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have h_combined_bound : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have h_shift_result := Real.add_one_le_exp Z
  refine ⟨Y, by linarith, st _ _ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) sum_bounded_by_next_growth opaque_implication_3 fun g submonoid_element_is_nonsingular hg => ?_⟩
  obtain ⟨i₀, I, -, -, q_bracket_bound, pm_identity, ev_negation_identity⟩ := perm_cond_apply c tuple_x _ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, y0_in_domain_X⟩ g _ submonoid_element_is_nonsingular rfl
  have r : (Real.exp Z)⁻¹ ≤ (diophantine_approximation_and_covering.finset_product_norm_ratio C (g *ᵥ D.y₀) / R) ^ R := by
    rw [hg, ← Real.exp_neg]
    refine (Real.exp_le_exp.2 (by linarith : -Z ≤ R * (-X - R))).trans ((Real.exp_nat_mul _ _).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _))
    rw [Real.exp_sub]
    exact div_le_div₀ ((Real.exp_pos _).le.trans dp) dp pair_relation_def (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact ⟨i₀, I, q_bracket_bound.mono (ball_subset_ball r), fun v m => (pm_identity v (ball_subset_ball r m)).2, r.trans ev_negation_identity⟩

theorem bounded_degree_leq {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (s : bounded_integral_element_bounded_integrality D R) : gl_scaling_invariance.spectral_gap_data D R :=
  ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩

theorem main_result_conclusion_2 (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (fr : galois_descent_iterated_bounds.h_injectivity_bound) (el : galois_descent_iterated_bounds.main_claim_30) (ke : galois_descent_iterated_bounds.bounded_kernel_degree_bound) (pi : galois_descent_iterated_bounds.nonvanishing_integer_point) (twisted_eval_hom : bounded_approximation_property_bounded_approximation_properties_2)
    {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F)
    (nm : uniform_filtration_lift_structure F S) (cn : diophantine_approximation_and_covering.image_density_property F) (ch : diophantine_approximation_and_covering.domain_topology_conditions F) (s_iota_equals_s_e_iota : diophantine_approximation_and_covering.prop_holds_diophantine_approximation_and_covering_5 F) (p0 : bounded_vector_congruence_condition F) (weight_div_mul_left : diophantine_approximation_and_covering.trivial_function_construction F S) (perm_cond_apply : diophantine_approximation_and_covering.local_analytic_chart_bound F S) :
    bounded_congruence_existence S (iterate_99 F) := fun D R b s l => by
  have f_preserves_bound := s.1
  have bounded_of_succ := s.2.1.1
  have s' := diophantine_approximation_and_covering.iterate_preserves_domain g s
  obtain ⟨c, tuple_x, -⟩ := (diophantine_approximation_and_covering.uniform_property_wrapper.at ch g s 0 1).1
  obtain ⟨k, matrix_right_inverse, st⟩ := bounded_matrix_existence (s' 9).1 c (s' 9).2.1.1 ((c_n_le_D_n c).trans (s' 9).2.1.1) (from_bound (s' 1) c tuple_x (diophantine_approximation_and_covering.A_9i_le_iterated_F g R))
    (diophantine_approximation_and_covering.uniform_property_wrapper.at cn g s 0 9).2 fun i j => (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (tuple_x (i, j, ()))).1.trans (by
      exact_mod_cast (gl_scaling_invariance.ad (s' 1).1 (j := 0) le_rfl (ring_hom_agreement_on_vanishing_elements (s' 1).1 (by decide))).trans (diophantine_approximation_and_covering.A_9i_le_iterated_F g R))
  obtain ⟨c₁, a1, h1⟩ := pi ke D _ (s' 2).1 (bounded_degree_leq (s' 2)) (diophantine_approximation_and_covering.uniform_property_wrapper.at p0 g s 0 2)
  obtain ⟨c₂, a2, h2⟩ := el D _ (s' 2).1 (bounded_degree_leq (s' 2)) ((twisted_eval_hom _ _ (s' 1).1 (le_trans (show _ ≤ A 9 R from by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply mu f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound) (g.le R))).imp
    fun _ h => ⟨h.1.trans (diophantine_approximation_and_covering.A_9i_le_iterated_F g R), h.2⟩)
  obtain ⟨k₁, matrix_left_inverse, unit_shift_lemma, nd⟩ := exists_bounded_index (s' 9).1 le_H_plus_one_times_pi c st (coefficient_relation h1 h2) (a1.trans (diophantine_approximation_and_covering.A_9i_le_iterated_F g R)) (a2.trans (diophantine_approximation_and_covering.A_9i_le_iterated_F g R))
    (diophantine_approximation_and_covering.uniform_property_wrapper.at (field_implies_property g s_iota_equals_s_e_iota) g s 0 9) (diophantine_approximation_and_covering.uniform_property_wrapper.at perm_cond_apply g s 1 9) tuple_x (diophantine_approximation_and_covering.uniform_property_wrapper.at s_iota_equals_s_e_iota g s 0 1).2.1
  exact (bounded_solution_existence_analytic_polynomial_approximation (s' 13).1 property_N (fun e => (fr e).2.1) (matrix_right_inverse.trans (diophantine_approximation_and_covering.A_9i_le_iterated_F g R)) (matrix_left_inverse.trans (diophantine_approximation_and_covering.A_9i_le_iterated_F g R)) unit_shift_lemma (s' 13).2.1.1
    ((nat_poly_bound_growth_bound_predicates f_preserves_bound (det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound (bounded_degree_leq s)) (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))).trans (diophantine_approximation_and_covering.A_9i_le_iterated_F g R (i := 0)))
    ((nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) f_preserves_bound⟩).r.trans (J.iterated_ack5_le_ack6 g (a := 1) (by decide) R)) (diophantine_approximation_and_covering.uniform_property_wrapper.at weight_div_mul_left g s 0 9) nd).imp
      fun _ h => ⟨h.1.trans ((diophantine_approximation_and_covering.A_9i_le_iterated_F g R (k := 18)).trans (diophantine_approximation_and_covering.iterate_bound_by_threshold g l)), h.2⟩
end fast_growing_bounds_algebraic.bounded_approximation_properties_2
