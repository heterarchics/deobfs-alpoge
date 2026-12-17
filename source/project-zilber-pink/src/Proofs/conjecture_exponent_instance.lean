import Proofs.analytic_ideal_germs
import Proofs.growth_bound_predicates_2
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int is_good_basis irreducibility_and_nonzero theta_functoriality commutant_of_lie_element cartan_matrix_condition embedding_data_automorphic_transfer_framework p_adic_norm_formula section_data compatible_subring_structure symplectic_structure isomorphism_intertwining number_field_height_bounds_2 integrality_conditions_main over_morphism_component_properties denominators_bounded_by)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval IsHomogeneous)
section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {M w : ℕ} {y : vec_2 D.n ℝ} (c : chart_data_structure D)
omit c in
theorem conjecture_exponent_16_extension_instance (ch : N.arc_relation_property) (property_N : N.structural_axioms) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (fr : Lie.analytic_torsor_property) (lv : F.theta_abelian_variety_heights) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (monomial_to_poly : group_action_analytic_solution.m_property)
    (block_embed : assignment_family) (matrix_map_subtype : graded_finite_generation.covering_condition_graded_module_integrality) (witt_trunc_lift : uniform_growth_bound) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (he : holomorphic_linear_decomposition_matrix_determinant_diophantine_approximation_2) (mul_e2_eq_self : divisibility_base_property) (dg : holomorphic_ideal_membership) (property_embedding_monotone_in_R : hypothesis_e_matrix_determinant_diophantine_approximation) : conjecture_exponent_16_extension := fun n => by
  obtain ⟨c₁, -, H⟩ := property_embedding_monotone_in_R n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d w_is_grade_zero fs h k hk y hy g tau_f_in_valuation_ring => ?_⟩
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (section_value_nonzero mul_e2_eq_self p d h hy)
  obtain ⟨μ, hμ⟩ := tower_base_case_bounds c hc ce monomial_to_poly mul_e2_eq_self wz he p d w_is_grade_zero (fun i => (fs i).1.1) h hy n0
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := translated_domain_properties c hy
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ one_le_I_one one_le_two_pow_nat positive_definite_preserved_by k_times_Co_le (by positivity) (fun i => by
    have f : D.symplectic_change_of_basis M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(symplectic_family_condition D).sub_mem ((symplectic_family_condition D).smul_mem (fs i).1 _)
      ((symplectic_family_condition D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := grow_function ch property_N cn block_embed matrix_map_subtype witt_trunc_lift p d f
    exact pullback_polynomial_growth_bound c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (lam_ge_1 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := block_diag_surjective_onto_scaled c hy (group_action_analytic_solution.bilinear_symplectic_bounds.max_distance c hc ce fr) g1
  have mG : shifted_finsupp_construction y c G ∈ symplectic_family_condition D := ⟨pushforward_satisfies_condition c g1.1, C, _, hC⟩
  have cone_membership_divisibility := (pushforward_analytic_at_zero c monomial_to_poly hy g1.1).differentiableAt
  have h_pderiv_analytic := ((pushforward_analytic_at_zero c monomial_to_poly hy (pullback_differentiable_on c tau_f_in_valuation_ring)).differentiableAt.fun_mul ((cone_membership_divisibility.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => p_lifts_to_ring y c g z * (G z ^ 2)⁻¹) 0 = a at h_pderiv_analytic
  have dA : Differentiable ℂ fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := positive_definite_preserved_by.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (translated_domain_membership_and_identity c (x := x) (f := 0) m).1)
  have A_j_le_F : shifted_finsupp_construction y c (fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ symplectic_family_condition D :=
    ⟨pushforward_satisfies_condition c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => chart_pullback_eval c (y := y) (G := fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖shifted_finsupp_construction y c (fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize shifted_finsupp_construction y c (fun z => p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at A_j_le_F hA hC'
  have mul_height_exp_bound_algebraic_dependence_transfer_3 := mul_mem (_root_.pow_mem mG 2) A_j_le_F
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := H D hn M ((derivation_as_end D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d mul_height_exp_bound_algebraic_dependence_transfer_3.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (s x) (s y) → ∀ γ ∈ D.tag_of M, multiplicative_action_instance γ x ≠ y → shifted_finsupp_construction y c G (multiplicative_action_instance γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) m
    refine eta2_over_eta3_cubed _ (translated_domain_membership_and_identity c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(translated_domain_membership_and_identity c m').2, show s (multiplicative_action_instance γ x) j = _ from (fs j).2 γ i x m, show s (multiplicative_action_instance γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have integer_matrix_one : ∀ γ : D.tag_of M, γ ≠ 1 → shifted_finsupp_construction y c G (multiplicative_action_instance γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (of_card_le_r lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D 1 k f x = f x := fun f x m => by
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from gl_int_to_matrix_R_one, unit_element_one cn m, one_pow, div_one]
  have p_adic_prime_nonzero : ∀ f, p_lifts_to_ring y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (translated_domain_membership_and_identity c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [integer_matrix_one γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← p_adic_prime_nonzero A, hA _ k_times_Co_le, shifted_finsupp_construction, sub_self, map_zero, add_zero, p_adic_prime_nonzero]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c hc ce v
    have submatrix_2 := fun γ : D.tag_of M => fun f m => ((chart_existence_implies_algebra_closure cn matrix_entry_bound_conjTranspose lv D).2.2 γ k f (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition γ.2)).1 m
    have fd : ∀ f, D.smooth_decay_condition f → prime_span_is_prime D (c.B *ᵥ u) f y = fderiv ℂ (p_lifts_to_ring y c f) 0 u := fun f o => by rw [pderiv_equals c o hy, fderiv_chart_pullback]
    have relation_monotone_zero_level := fun f (o : D.smooth_decay_condition f) => (pushforward_analytic_at_zero c monomial_to_poly hy (pullback_differentiable_on c o)).differentiableAt.hasFDerivAt
    refine ((l_fixes_vector_c y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (submatrix_2 γ _ mul_height_exp_bound_algebraic_dependence_transfer_3).1, (((relation_monotone_zero_level _ (analytic_invariant_under_group c (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition γ.2) mG).1).pow 2).fun_mul (relation_monotone_zero_level _ (submatrix_2 γ _ A_j_le_F).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (p_lifts_to_ring y c (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k (shifted_finsupp_construction y c G ^ 2 * A))) _ 0).fderiv,
        p_adic_prime_nonzero, integer_matrix_one γ q]
      simp
    rw [fd _ (submatrix_2 1 _ mul_height_exp_bound_algebraic_dependence_transfer_3).1, fd _ tau_f_in_valuation_ring, ((cone_membership_divisibility.hasFDerivAt.pow 2).fun_mul h_pderiv_analytic |>.congr_of_eventuallyEq
      ((cone_membership_divisibility.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (p_lifts_to_ring y c g) _ 0).fderiv,
      ((cone_membership_divisibility.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (p_lifts_to_ring y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((one_le_I_one.eventually_mem k_times_Co_le).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (chart_pullback_eval c m) (hA z m))) :
          HasFDerivAt (p_lifts_to_ring y c (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D (1 : D.tag_of M) k (shifted_finsupp_construction y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]⟩]
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
