import Proofs.power_bound_monotonicity
import Proofs.bounded_field_degree_2
import Proofs.free_lattice_card_bounds
import Proofs.eigenvalue_torsion_height
import Proofs.hensel_lift_transcendence
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A hiding power_bounds
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
include h
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p}
theorem opaque_composition_final_hypothesis_bundle (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (property_N : algebraic_group_decomposition.integral_lattice_basis_property) : final_hypothesis_bundle := by
  intro S fib _ leaf_2 _ fb red coherence_axiom_holds property_one_from_group_and_function opaque_lie_decomposition_result uniform_existence_from_semisimple_squarefree_root galois_stability_of_solution_set_power_series_solution_and_eigenvalue hgt galois_image_membership gcd_in_span_bound D ite_choice eventually_bounded_equiv g ζ z
  obtain ⟨c1, -, h1⟩ := hensel_lift_consequence_under_seven_hypotheses ty nat gl_int_to_matrix_R fb property_N leaf_2 red D _ g ite_choice
  obtain ⟨linear_bound_coefficient, -, h5⟩ := coherence_axiom_holds D _ g ite_choice
  obtain ⟨main_result_final, -, reduction_coordinate_height_dichotomy⟩ := property_one_from_group_and_function D _ g ite_choice
  obtain ⟨c2, h2⟩ := hgt D g ite_choice (opaque_lie_decomposition_result D ite_choice eventually_bounded_equiv)
  obtain ⟨abs_le_one_cases, m, h3⟩ := galois_image_membership g.toapprox_condition_A
  have shifted_finsupp_construction := g.eq_on_X_from_aeq.2.2.2
  have := shifted_finsupp_construction.fin.2.1
  choose n ball_norm_equivalence c quarter_min r combined_gauge_map h0 using fun a : matrix_degree_bounded.tale_data_structure (S.C D) g.s g.K₁ g.N₀ => fast_growing_bounds_algebraic.bounded_field_degree_framework.nat_mul_exp_sub_one_le (fib g.toapprox_condition_A a z)
  choose main_result_step_three k_sigma_bound h4 using fun n => (gcd_in_span_bound n).ex
  obtain ⟨c₀, hc⟩ := fast_growing_bounds_algebraic.bounded_field_degree_framework.finite_set_upper_bound_degree_addition (S := (fast_growing_bounds_algebraic.bounded_field_degree_framework.good_point_structure_analytic_rigidity_jet_transfer S D).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds ζ)))) shifted_finsupp_construction.fin.1 (fun a => ((c a + c2 + 2) * (abs_le_one_cases + 1) + 1) * main_result_step_three (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + linear_bound_coefficient + main_result_final).factorial + 0) + 1 + abs_le_one_cases * c a) fun _ m => fast_growing_bounds_algebraic.bounded_field_degree_framework.g_mem_implies_well_founded (g := g) m
  refine ⟨c₀, fun y k η U t B i ho ge de monomial_eval_polynomial_representation_degree => ?_⟩
  obtain ⟨a, admissible_from_relation, x, F, o⟩ := shifted_finsupp_construction.gen y i.1
  replace hc := hc ⟨a, admissible_from_relation, rfl⟩
  obtain ⟨k', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := h2 a admissible_from_relation x y F k η U t B o i ho ge de monomial_eval_polynomial_representation_degree
  obtain ⟨q, q_bracket_bound, pm_identity, Λ, -, q0, ev_negation_identity⟩ := uniform_existence_from_semisimple_squarefree_root D g.toapprox_condition_A F y (frame_at_zero_iff.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, parameterized_level_map⟩ := g.hH.1.factorial_unit_implies_H_properties
  have γ := (parameterized_level_map _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have eta_pos := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have opaque_implication_3 := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast card_le_two_pow_T : _ ≤ (c a : ℝ) * _).trans (scalar_mul_le_power_sum t1 (d0 _) t2)
  obtain ⟨k₂, b, h_card_bound_17, s2_computable, avg_point_eq, delta_prime, q', four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q q_bracket_bound k_leq_R_bound (exists_shifted t1 opaque_implication_3 (by omega))
    (fun l i j => bounded_rational_scaling.le (l1 l i j) (exists_shifted t1 le_rfl (by omega))) (fun σ u z v => (choice_q_H_pi_bound _).1 (galois_stability_of_solution_set_power_series_solution_and_eigenvalue D g ite_choice a admissible_from_relation x y F U t σ o ge
      (combined_gauge_map a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (block_matrix_assembly (some i)).1) z ((choice_q_H_pi_bound z).2 v))) pm_identity fun z => by
      rw [← choice_q_H_pi_bound, ← ev_negation_identity]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.G_is_in_domain q_bracket_bound).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (abs_le_one_cases + (c a + 1)) := (by exact_mod_cast avg_point_eq : _ ≤ (abs_le_one_cases : ℝ) * _).trans (scalar_mul_le_power_sum t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ bounded_rational_scaling (T ^ ((c a + c2 + 2) * (abs_le_one_cases + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨h_card_bound_17 (block_matrix_assembly i).1, bounded_rational_scaling.le (block_matrix_assembly i).2 (exists_shifted t1 (scalar_mul_le_power_sum t1 (by linarith) sum_bounded_by_next_growth) (by nlinarith))⟩, fun i => ⟨(delta_prime i).1, bounded_rational_scaling.le (delta_prime i).2
      (exists_shifted t1 (intertwining_pow (by positivity) (pad_prefix t1 (exists_shifted t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ abs_le_one_cases.le_succ))⟩⟩
  obtain ⟨r₀, product_sum_eval, height_zero_real, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) s2_computable (exists_shifted t1 opaque_implication_3 (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have f_i_nonzero := (c1 + linear_bound_coefficient + main_result_final).factorial_pos
  refine ⟨r₀ * _, _, product_sum_eval, mul_pos height_zero_real f_i_nonzero, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (bound_iterated.trans h_card_bound_17)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans avg_point_eq).trans ((Nat.mul_le_mul_left _ card_le_two_pow_T).trans
      (mul_assoc abs_le_one_cases _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact exists_shifted t1 (pad_prefix t1 (exists_shifted t1 (r1.trans (intertwining_pow (by positivity) (pad_prefix t1 (exists_shifted t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (exists_shifted t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (scalar_mul_le_power_sum t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl p_is_nonunit fx
  have l : c1 + linear_bound_coefficient + main_result_final < p := not_le.1 fun u => p_is_nonunit ((hasDerivAt_product_scaled.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := minimum_exponential_sum_implies_zero_derivative p e.v fun u => p_is_nonunit (u.mul_right _)
  have matrix_conjugate := reduction_coordinate_height_dichotomy p e rfl (by omega) 1
  simp only [pow_one] at matrix_conjugate
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have graded_alg_hom_iterated : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.valuation_power_set_bound _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (deep_algebraic_existence_result (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((matrix_conjugate P).2 P' u).1 P Q' v).1 eq_refl_idempotent_eigenvalue_bounds, ((matrix_conjugate P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) admissible_from_relation o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (combined_gauge_map a (A.comap x) fun i => graded_alg_hom_iterated (.inl (some i))) (mem_of_mem_le (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => graded_alg_hom_iterated (.inr i))) four_arg_typed_product)
    field_extension_rational_function_closure).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.G_is_in_domain (membership_relaxation four_arg_typed_product)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((choice_q_H_pi_bound w).trans (pointwise_has_witness w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.G_is_in_domain (membership_relaxation four_arg_typed_product)).1).eq_iff
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
