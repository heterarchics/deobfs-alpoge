import Proofs.matrix_entry_uniform_bounds
import Proofs.polynomial_function_closure
import Proofs.coroot_sum_transfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main embedding_data_automorphic_transfer_framework)
open galois_descent_framework.galois_eigenvalue_adjoint_action (iff_bijective_x)
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem existence_bounded_discriminant {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {S : zeta_measure_structure} (sz : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D normalized_valuation_ratio_diophantine_approximation_and_valuation) (coefficient_true_branch : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation S D D.n normalized_valuation_ratio_diophantine_approximation_and_valuation) (c : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D) :
    ∃ w r z, ∃ Δ ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, embedding_data_automorphic_transfer_framework D 3 w (r := r) z Δ := by
  have := fast_growing_bounds_algebraic.gl_scaling_invariance.det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound sz
  obtain ⟨_, _, _, _, h⟩ := coefficient_true_branch
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((transpose_relation D.L ℤ).det.natAbs + 3) 3 c.cut.exists_decomposition.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) coe_matrix_one).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, e⟩
theorem structural_property_S_parametric_polynomial_construction_3 (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (top_level_sigma_equals_base : local_contractibility) (S : zeta_measure_structure) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.main_claim_40_from S := by
  intro fr D normalized_valuation_ratio_diophantine_approximation_and_valuation cr mk_derivative_from_leibniz coefficient_true_branch
  have f_preserves_bound := mk_derivative_from_leibniz.tower_one_lower_bound
  have := mk_derivative_from_leibniz.sz.1
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  obtain ⟨w, r, z, Δ, _, E⟩ := existence_bounded_discriminant f_preserves_bound mk_derivative_from_leibniz.sz coefficient_true_branch cr
  obtain ⟨c, PP, re, -, monomial_inverse_map, -⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.truncated_composition_in_kernel mk_derivative_from_leibniz.red
  obtain ⟨c1, _, sum_of_coefficients⟩ := mk_derivative_from_leibniz.exists_integer_vector_sequence
  obtain ⟨c2, _, el⟩ := mk_derivative_from_leibniz.adjoin_computation_bound_from_galois
  obtain ⟨abs_le_one_cases, _, fx⟩ : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.uniform_vanishing_bound_witness_extraction D.n 1 c := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, (fr D.n).2.2.2.2 1⟩
  obtain ⟨s, _, hs⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.exists_uniform_bound_on_matrix_entries f_preserves_bound mk_derivative_from_leibniz.sz
  obtain ⟨Y, hY, indexed_family_pullback_along_sigma⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (normalized_valuation_ratio_diophantine_approximation_and_valuation * T ^ 2 + D.n + 2) ^ c1) ∧ polynomial_growth_bound_matrix_dominated_growth Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow⟩
  have : Y 2 ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation := by rw [hY]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  obtain ⟨e, p_adic_prime_nonzero, he⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.growth_bound_from_sequence_condition (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ abs_le_one_cases)
    (by repeat' first | exact indexed_family_pullback_along_sigma | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow)
  refine ⟨e, p_adic_prime_nonzero.trans (by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun y U B M o de over_morphism_component_properties M0 block_matrix_type => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ
  refine via_mul_vec_lin cn property_B_monotone_in_R lv action_preserves_subspace_and_rank hγ (le_H_plus_one_times_pi D U y o).2.2.2.1 ?_
  replace o := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1
  replace de := bounded_lattice_approximation.map_preserves_dependence g de
  replace over_morphism_component_properties : almost_complex_lattice_automorphic.E.transfer_relation_at_N D (U.map (int_vec_to_rat γ).mulVecLin) := over_morphism_component_properties.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : gl_int_to_matrix_R ℚ γ *ᵥ gl_int_to_matrix_R ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]
    rw [← map_mulVecLin_commutes g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, parabolic_automorphism_structure.commutator_x (ad_int_equivariance g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [map_mulVecLin_commutes g]
  generalize U.map (int_vec_to_rat γ).mulVecLin = U at o de over_morphism_component_properties
  generalize multiplicative_action_instance γ y = y at o hr
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := gen le_H_plus_one_times_pi o over_morphism_component_properties
  obtain ⟨t, x, m, p, n, b⟩ := sum_of_coefficients U y _ _ G o (integral_lift_result.mono (monomial_inverse_map P hP U y B hr o de).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, shift_two, degree_triple, -, square_cubic_bound⟩ := (el x m.1 t _ (computable_snd_snd_triple p)).2 (integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework b fun i => integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := degree_triple.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨shift_two, degree_triple, fixed_point_under_eigenvalue_condition (fun b => (square_cubic_bound b).2) (computable_snd_snd_triple p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ fixed_point_subgroup (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [fixed_point_subgroup, sub_mulVec, sub_eq_zero]) (square_cubic_bound b)
  obtain ⟨l1, choice_q_H_pi_bound⟩ := orbit_set_def le_H_plus_one_times_pi galois_gl_finite_fiber_3 ((galois_gl_finite_fiber_3 D U y o).1 x m).1 p (strong_implies_weak_condition (d2 0).1) z fun b q => eta2_over_eta3_cubed _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [schmidt_subspace_conditions, ← l1, ← choice_q_H_pi_bound] at k
  rw [Fin.sum_univ_one] at d1
  refine divisibility_transfer_parametric_polynomial_construction_3 (top_level_sigma_equals_base D w r _ Δ M _ y x _ E M0 block_matrix_type (le_H_plus_one_times_pi D U y o).2.2.2.1 ⟨m.1, real_span_mono.2 (order_reversal le_rfl) m.2⟩
    (divisibility_transfer_parametric_polynomial_construction_3 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds floor_log_theta_inverse_over_f)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem bounded_finset_covering_orbits {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (M_of : step_2_commutator_property) (_ : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (submatrix_2 : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_to_D D c) {Cb : ℝ} (_ : ⌈Cb⌉₊ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (c : ℝ) : ∃ k ≤ fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ P P', fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.good_element_condition_matrix_entry_uniform_bounds D P c normalized_valuation_ratio_diophantine_approximation_and_valuation → fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.good_element_condition_matrix_entry_uniform_bounds D P' c normalized_valuation_ratio_diophantine_approximation_and_valuation →
    fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.pair_goodness_condition D P P' c Cb → fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.pair_goodness_condition D P' P' c Cb → ∀ y U (B : ℕ), D.approximable_by_witness P c y → D.stewart_theorem_identity U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B →
    ∃ S : Finset (vec_2 D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.shifted_set (D.exists_commute U) y, ∀ γ ∈ D.tag_of 3, transfer_structure_congruence.root_data_structure D (D.exists_commute U) t x →
      |fixed_subfield_def D t t| ≤ B → D.approximable_by_witness P' c (multiplicative_action_instance γ x) → multiplicative_action_instance γ x ∈ S := by
  obtain ⟨a, _, ha⟩ := submatrix_2
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  obtain ⟨k, kl, hk⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.polynomial_eval_growth_bound_lie_algebra_determinant_bounds ((2 * (C normalized_valuation_ratio_diophantine_approximation_and_valuation * (((C normalized_valuation_ratio_diophantine_approximation_and_valuation * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈Cb⌉₊ * (.X + 1) + C ⌈Cb⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk kl
  simp only [Fintype.card_prod, Fintype.card_fin] at kl
  refine ⟨k, kl.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun P P' h1 h2 h3 h4 y U B r sc_inv_lam_pow_c d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, gamma_bound_to_self_bound, -⟩ := le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1
  obtain ⟨s, v, predicate_from_base_condition, -⟩ := h1 U y B r sc_inv_lam_pow_c.1 d
  obtain ⟨N, nb, mk_derivative_from_leibniz⟩ := (ha (D.exists_commute U) _ ((ha U _ s).2 ⊥ (show (⊥ : nat_le_mul_class D.n) ≤ _ from bot_le)).2).1 y gamma_bound_to_self_bound
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f (normalized_valuation_ratio_diophantine_approximation_and_valuation * N ^ 2 + ⌈Cb⌉₊ * (B + 1) + ⌈Cb⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : vec_2 D.n ℝ) => ∃ V t, D.compatible_tau_lie V p ∧ D.projection_structure_step_filtration_projection V N (of fun i j => d (0, i, j)) ∧
      transfer_structure_congruence.root_data_structure D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - int_matrix_to_real_matrix_quadratic_form_bounds (of fun i j => d (2, i, j)) *ᵥ y ∈ real_span_lie V) (by
    rintro d p q ⟨V, t, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ ⟨V', t', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩
    obtain rfl := le_antisymm (computable_pred_nat_le_computable_function_closure_5 a2 a1 fun _ => (k_leq_R_bound.2 _).1) (computable_pred_nat_le_computable_function_closure_5 k_leq_R_bound bound_iterated fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_L_injective_char_zero D.mem
      (by rw [adjoint_commutes_with_coe, adjoint_commutes_with_coe, a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly] : ad D.L ℚ (cast_vec_int_to_rat t) = ad D.L ℚ (cast_vec_int_to_rat t'))) i)
    refine injectivity_on_fiber galois_gl_finite_fiber_3 bound_iterated ⟨a1.1, ((real_span_lie V).smul_mem_iff (zeta_eval_pair predicate_from_base_condition).ne').1 ?_⟩ a3 card_le_two_pow_T
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ackermann_bound_by_A le_two_pow_T)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g ((galois_gl_finite_fiber_3 D _ y gamma_bound_to_self_bound).1 x m).1).1
  obtain ⟨-, v', h_ev_submodule_transfer, bound_iterated⟩ := h2 _ _ N r' o' (bounded_lattice_approximation.map_preserves_dependence g mk_derivative_from_leibniz)
  have p' := group_action_preserves_relation_bounded_approximation_properties_3 g pi
  have k_leq_R_bound := h4 _ _ _ _ (B + 1 : ℕ) r' r' (ad_L_anticommutes_with (computable_snd_snd_triple p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← ad_trace_bilinear_form, ← fixed_subfield_def, invariance_under_gamma g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have card_le_two_pow_T := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, transpose_mul, mul_assoc, inverse_transform_action g, ← mul_assoc, pow_four_le_two_pow predicate_from_base_condition (exists_intermediate_set sc_inv_lam_pow_c m).1, ← mul_assoc]
    refine congrArg (· * _) (matrix_bilinear_form_injective fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.linear_form_agrees_on_coset (le_H_plus_one_times_pi D _ y gamma_bound_to_self_bound).2.2.2.1 m.2
      (real_span_mono.2 (order_reversal le_rfl) (poly_q_is predicate_from_base_condition b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact ad_H_is_diagonalizable predicate_from_base_condition sc_inv_lam_pow_c.1)
  refine extended_structure_polynomial_ring_hom_triangulation (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_ev_submodule_transfer, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(bound_iterated i j).trans (Nat.cast_le.2 (by omega)), (e_is (k_leq_R_bound i j)).trans (Nat.cast_le.2 (by omega)),
      (e_is (card_le_two_pow_T i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := Q_to_B sc_inv_lam_pow_c.1 (poly_q_is predicate_from_base_condition (y - u)) fun z k => (p_ne_two_jet_integral_uniqueness predicate_from_base_condition _ k).trans (mul_eq_zero_of_right _ ((dot_product_symmetry _ _).trans
      (((M_of D).2 y sc_inv_lam_pow_c.1.1).2.2 U ((field_descent_valuation_3 D U y).2 sc_inv_lam_pow_c).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, two_pow_le_ack_three predicate_from_base_condition sc_inv_lam_pow_c.1 hu] at e
    change (B : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds γ.1 *ᵥ x - int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * v) *ᵥ y ∈ _
    rw [determinant_mul_lie_lattice_entry_bounds, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact bounded_lattice_approximation.span_membership_under_map (Submodule.smul_mem _ _ (add_mem m.2 hz))
theorem property_S_from_hypotheses (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (c1 : zero_sum_existence) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (cartan_element_bracket_action : relation_preservation_under_U)
    (M_of : step_2_commutator_property) (span_of_algebra_map_image : frobenius_lift_framework) (pc : expressible_by_small_circuit) (specialized_chart_implication : pair_transition_existence) (opaque_implication_3 : diophantine_approximation_and_covering) (S : zeta_measure_structure) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.field_extension_congruence S := by
  classical
  intro D normalized_valuation_ratio_diophantine_approximation_and_valuation mk_derivative_from_leibniz
  have f_preserves_bound := mk_derivative_from_leibniz.tower_one_lower_bound
  obtain ⟨c, PP, re, _, monomial_inverse_map, Cb, tuple_x, bs⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.truncated_composition_in_kernel mk_derivative_from_leibniz.red
  obtain ⟨K, _, sum_bounded_by_next_growth⟩ := bounded_finset_covering_orbits f_preserves_bound lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 action_preserves_subspace_and_rank M_of mk_derivative_from_leibniz.sz.1 mk_derivative_from_leibniz.submatrix_2 tuple_x c
  obtain ⟨e, el, he⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.polynomial_eval_growth_bound_lie_algebra_determinant_bounds (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun y k₀ U t x B hk sc_inv_lam_pow_c de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have j_is_integral := (action_preserves_subspace_and_rank D D _ U y ((lv D 3).2 γ g) sc_inv_lam_pow_c.1).2.2.2.2 sc_inv_lam_pow_c
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at j_is_integral
  choose! Q box_theta_transform hQ using fun P' (h' : P' ∈ PP) => sum_bounded_by_next_growth P P' (monomial_inverse_map P hP) (monomial_inverse_map P' h') (bs P hP P' h') (bs P' h' P' h') _ _ B hr j_is_integral (bounded_lattice_approximation.map_preserves_dependence g de)
  obtain ⟨k₁, i₁, d₁⟩ := (opaque_implication_3 D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (opaque_implication_3 D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, index_map_apply, matrix_map_subtype, -⟩ := existence_compatible_element le_H_plus_one_times_pi field_descent_valuation_3 c2 m0 c1 matrix_entry_bound_conjTranspose cartan_element_bracket_action m sc_inv_lam_pow_c h
    obtain ⟨t', p, q⟩ := preservation_under_equivalence m0 span_of_algebra_map_image pc specialized_chart_implication mv (k D v' v index_map_apply.symm U U matrix_map_subtype).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (bounded_lattice_approximation.action_preserves_parabolic g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' _ _ (map_mulVecLin_commutes g ▸ (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g (le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (map_mulVecLin_commutes g ▸ group_action_preserves_relation_bounded_approximation_properties_3 g p) (by rwa [invariance_under_gamma g, q]) r⟩, _, bounded_lattice_approximation.action_composition_group_action_height_bounds_2 β γ x' ▸
        ((m0 D (transfer_from_class _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (box_theta_transform P' h').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) le_rfl)))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => property_under_scaling lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 action_preserves_subspace_and_rank c2 m0 c1 matrix_entry_bound_conjTranspose cartan_element_bracket_action m m' sc_inv_lam_pow_c h⟩
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
