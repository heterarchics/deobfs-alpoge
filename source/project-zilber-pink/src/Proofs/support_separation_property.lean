import Proofs.scaled_factorization_equivariance
import Proofs.summability_growth_filtration
import Proofs.ackermann_valuation_transfer
import Proofs.analytic_ideal_germs

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.braid_structure
open Matrix Filter Topology Metric automorphic_forms.integer_matrix_properties
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (group_action_preserves_subset gl_rep_one action_composition_group_action_height_bounds_2 int_matrix_mul_compat_complex vector_x lam_ge_1)

theorem _root_.fast_growing_bounds_algebraic.pair_factorization_definitions.auxiliary_analyticity_conclusion.approximation_membership_and_bound_summability_approximation (cn : image_density_property) {D : data_bundle_almost_complex_lattice_automorphic} (c : group_action_analytic_solution.chart_data_structure D) {M a k : ℕ} {Γ : Subgroup (gl_int D.n)} (le : Γ ≤ D.tag_of M)
    {h : vec_2 D.n ℝ → ℂ} {C : ℝ} (hh : D.smooth_decay_condition h) (b : ∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) (derivation_vanishes_on_k0 : 2 * (a + 2 * (D.n * D.n + 2)) ≤ k) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers.final_property D Γ k h ∈ D.tempered_analytic_functions ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.hensel_structure D Γ k (good_tuple_structure_polynomial_representation_and_determinant_solvers.final_property D Γ k h) := by
  have submatrix_2 : Summable fun A : sq_matrix D.n ℤ => (1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)|)⁻¹ ^ (D.n * D.n + 2) := by
    haveI : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
    have o : ∀ A : sq_matrix D.n ℤ, 1 ≤ 1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)| := fun A => le_add_of_nonneg_right (by positivity)
    have h := summable_inverse_power_rho (fun (A : sq_matrix D.n ℤ) (p : Fin D.n × Fin D.n) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
      congrFun e (i, j)) _ 1 1 o fun A p => by
        linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
    rwa [one_mul, Fintype.card_prod, Fintype.card_fin] at h
  generalize D.n * D.n + 2 = m at submatrix_2 derivation_vanishes_on_k0
  have la : ∀ γ : Γ, preserves_structure D.L D.y₀ γ.1 := fun γ => group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (le γ.2)
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.galois_coefficient_uniform_bound (D := D) L.lie_algebra_property_instance
  obtain ⟨u, hu, h1⟩ : ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖multiplicative_action_instance γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, (submatrix_2.comp_injective (i := fun γ : Γ => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (lam_ge_1 _) (lam_ge_1 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (la γ) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : automorphic_data_axioms D.X (fun γ : Γ => multiplicative_action_instance γ.1) (fun γ => D.twisted_determinant (integer_cast_bound_at_level D γ.1)) (fun y => √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => group_action_preserves_subset (la γ) u, fun y _ => gl_rep_one y, fun γ δ y u => ⟨action_composition_group_action_height_bounds_2 _ _ y,
      (congrArg (D.twisted_determinant · y) (int_matrix_mul_compat_complex γ.1 δ.1)).trans ((vector_x cn (la δ) u).2.1 _)⟩, fun γ y u => by
        rw [← (vector_x cn (la γ) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, lam_ge_1 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, mu_prime_at_base, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) derivation_vanishes_on_k0)
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : Γ, D.smooth_decay_condition (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ.1 k h) := fun γ => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_invariant_under_group c (la γ) ⟨hh, C, a, b⟩).1
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _).1 (fun y hy => (vector_x cn (la γ) hy).1) k
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ γ : Γ, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)), fun y hy => by
      obtain ⟨g_at_base, g1, -, g2, -⟩ := g y hy
      have matrix_right_inverse := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (lam_ge_1 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (lam_ge_1 y)) m)))) mu_prime_at_base))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one g_at_base.le g1 two_ne_zero)) g_at_base.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left matrix_right_inverse (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  exact ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.summable_family_analytic_membership c ho (hu.mul_left _) extract_witness_from_existential_bounded_field_degree_framework).1, fun γ i y hy => K.measure_m_equals_opaque_constant k ⟨γ, i⟩ hy⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.braid_structure

namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property assignment_family)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition group_action_preserves_subset gl_rep_one action_composition_group_action_height_bounds_2 lam_ge_1 unit_element_one)

theorem _root_.fast_growing_bounds_algebraic.pair_factorization_definitions.auxiliary_analyticity_conclusion.main_result_88 (ch : N.arc_relation_property) (property_N : N.structural_axioms) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (fr : Lie.analytic_torsor_property) (lv : F.theta_abelian_variety_heights) (cn : image_density_property)
    (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (monomial_to_poly : group_action_analytic_solution.m_property) (block_embed : assignment_family) (matrix_map_subtype : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.covering_condition_graded_module_integrality) (witt_trunc_lift : uniform_growth_bound) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (he : holomorphic_linear_decomposition_matrix_determinant_diophantine_approximation_2) (mul_e2_eq_self : divisibility_base_property) (dg : holomorphic_ideal_membership) :
    fast_growing_bounds_algebraic.pair_factorization_definitions.support_separation_property := by
  intro D M k r s 𝒯 p d _ wt Γ le b w hb hn hr hk hw y hy
  have fs := transcendence_flatness_framework.P.componentwise_preserves_property wt
  have h : ∀ j f, D.symplectic_change_of_basis M (k * j) f → W.Int D.X Set.univ j f s := fun j f q => by
    obtain ⟨P, p1, p2⟩ := (wt.2 j f).1 q
    refine ⟨Polynomial.X - Polynomial.C P, Polynomial.monic_X_sub_C P, fun m => ⟨?_, fun _ => trivial⟩, fun x hx => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, p2 x hx, sub_self]⟩
    rw [Polynomial.natDegree_X_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simpa using p1.neg
    · simpa using MvPolynomial.isHomogeneous_one (Fin r) ℂ
    · simpa using MvPolynomial.isHomogeneous_zero (Fin r) ℂ 0
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (section_value_nonzero mul_e2_eq_self p d h hy)
  obtain ⟨μ, hμ⟩ := tower_base_case_bounds c hc ce monomial_to_poly mul_e2_eq_self wz he p d wt.1 (fun i => (fs i).1.1) h hy n0
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := translated_domain_properties c hy
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := dg _ _ ((4 * D.n + 1) * k) _ μ _ one_le_I_one one_le_two_pow_nat positive_definite_preserved_by k_times_Co_le (Nat.mul_pos (Nat.succ_pos _) wt.1) (fun i => by
    have f : D.symplectic_change_of_basis M k fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(symplectic_family_condition D).sub_mem ((symplectic_family_condition D).smul_mem (fs i).1 _)
      ((symplectic_family_condition D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := grow_function ch property_N cn block_embed matrix_map_subtype witt_trunc_lift p d f
    exact pullback_polynomial_growth_bound c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (lam_ge_1 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := block_diag_surjective_onto_scaled c hy (group_action_analytic_solution.bilinear_symplectic_bounds.max_distance c hc ce fr) g1
  obtain ⟨f1, f2⟩ := fast_growing_bounds_algebraic.pair_factorization_definitions.auxiliary_analyticity_conclusion.approximation_membership_and_bound_summability_approximation cn c le (pushforward_satisfies_condition c g1.1) hC (k := w)
    (le_trans (by gcongr) ((fast_growing_bounds_algebraic.K.ackermann_bound_index_leq_A1 hb (2 * (b * ((4 * b + 1) * b) + 2 * (b * b + 2)))).trans hw))
  have integer_matrix_one : ∀ γ ∈ D.tag_of M, γ ≠ 1 → shifted_finsupp_construction y c G (multiplicative_action_instance γ y) = 0 := fun γ i q => by
    have m' := group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) hy
    refine eta2_over_eta3_cubed _ (translated_domain_membership_and_identity c (f := 0) m').1 (fun z => q (congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r lv d hy ⟨γ, i⟩ ?_))) fun j => ?_
    · show multiplicative_action_instance γ y = y
      rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(translated_domain_membership_and_identity c m').2, show s (multiplicative_action_instance γ y) j = _ from (fs j).2 γ i y hy, show s (multiplicative_action_instance γ y) i₀ = _ from (fs i₀).2 γ i y hy]
      ring
  refine ⟨_, f1, f2, ?_, fun β i q => (tsum_congr fun γ => ?_).trans tsum_zero⟩
  · have e : good_tuple_structure_polynomial_representation_and_determinant_solvers.final_property D Γ w (shifted_finsupp_construction y c G) y = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D 1 w (shifted_finsupp_construction y c G) y := tsum_eq_single (1 : Γ) fun γ q => by
      exact div_eq_zero_iff.2 (.inl (integer_matrix_one γ (le γ.2) fun e => q (Subtype.ext e)))
    rw [e, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, unit_element_one cn hy, one_pow, div_one, shifted_finsupp_construction, sub_self]
    exact g2
  · rw [← action_composition_group_action_height_bounds_2, integer_matrix_one _ (mul_mem (le γ.2) i) fun e => q (by rw [eq_inv_of_mul_eq_one_right e]; exact inv_mem γ.2), zero_div]
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
