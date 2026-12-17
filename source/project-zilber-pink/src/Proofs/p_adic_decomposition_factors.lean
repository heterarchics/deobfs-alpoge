import Proofs.adic_approximation_congruence
import Proofs.bounded_field_degree_2
import Proofs.hensel_teichmuller_lift_steps
import Proofs.standard_structure_prop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix K A MvPowerSeries IsLocalRing
open filtration_structure_filtration_weight_decomposition (map_weight_support_and_adic_conditions_3 action_inverse_id bounded_det_F bounded_mul_F one_weight_support_and_adic_conditions quotient_ker_map_first relation_mul_limit_integral_valuation product_inverse_in_S inv_map_ring_hom map_weight_support_and_adic_conditions_4)
open modulus_exponent_shifted hiding constraint_relaxation
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
abbrev prop_at_zero_p_adic_approximation_main_2 {term_lkhxgh Sₜ} {Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop} (_ : tower_positive_condition term_lkhxgh Sₜ Q) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ}
  [Fact p.Prime] (e : p_adic_data_structure D C p) : Prop := Q e 0
abbrev loc_prop_forall_lambda {term_lkhxgh Sₜ} {Q : ∀ (_ : ℕ) {n l : ℕ}, frobenius_lift_framework.graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop} (_ : prime_bounded_dot_product_condition term_lkhxgh Sₜ Q) {p : ℕ} (e : Loc p) : Prop :=
  ∀ Λ, Q p e.H e.μ Λ 0
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p N N' m : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {P Q : triplet_structure e} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} {h h' h₃ b : sq_matrix e.s.N e.K}
  {r : PerfectoidData e.toLoc} {G G' Γ k k' : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W)} {G₀ γ : sq_matrix e.s.N e.W} {ε : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W →+* e.w.V} {φ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m e.W}
variable (E : comprehensive_algebraic_structure e) (embed_to_r_vector : power_series_ring_properties)
include E
theorem transformed_element_property {modified_derivative_sequence : derivation_extension_step3} (nb : loc_prop_forall_lambda modified_derivative_sequence e.toLoc) (Δ : uniformizer_structure Λ P) (φ i) : derivation_compatibility_condition_p_adic_valuation_galois_2 e.H Δ.a (e.prod_pow_units Δ.c φ) (Δ.a.d i) (.id _) Δ.F Δ.k⁻¹ := by
  obtain ⟨f1, -, φ, G, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := Δ.iso
  obtain ⟨-, _, -, u⟩ := Δ.inverse_transition_map
  have o := Δ.ok.1
  exact nb Λ _ _ _ o _ _ _ _ ⊤ _ e.sigma_on_W Δ.a.φ (.id _) Δ.F Δ.a.G G _ (lift_trivial_congruence e u.1 f) (phi_satisfies_lift E Δ)
    ⟨1, (E.K Λ).one_2 o (teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three o.pad.1) Δ.a.φ, (one_mul _).symm⟩ l_fixes_vector_c (isometry_inverse bracket_mul_vec_commute_phi ((isUnit_iff_isUnit_det _).1 f1.1)) _
    (derivation_vanishes_via_etale (lift_p_exists E) (E.leaf_2.2 p e.toLoc).2.2.2.2.1.2 o.pad.1 _ C)
include embed_to_r_vector
theorem existence_decomposition_factors {combined_p_adic_implicit_function_existence : power_series_lift_step4} (eval_theta : loc_prop_forall_lambda combined_p_adic_implicit_function_existence e.toLoc) (Δ : uniformizer_structure Λ P) (w_of_EE_identity : e.unit_congruence_pair Λ b Δ.h (Δ.a.G.map constantCoeff)) (sl : e.equivalence_mod_G h₃ Δ.h)
    {G : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)} (wn : index_type_third_coproduct p e.H e.μ Λ G) (w : e.unit_congruence_pair Λ b h₃ (G.map constantCoeff)) :
    ∃ ξ κ Y, compatible_family_truncated_gauge_approximation p e.H e.μ Λ Δ.a r.φ₁ G ξ κ ∧ weight_decomposition_data e.H Δ.a (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) Y ∧ minimal_idempotent_structure 0 Λ κ ∧
      κ.map constantCoeff * Y ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ Δ.h = h₃ * matrix_to_complex e (κ.map constantCoeff * Y) := by
  obtain ⟨_, s2, cancellation_mod_three⟩ := sl
  obtain ⟨j, delta_x_expansion_sum, rfl⟩ := E.eqv_scaling.1 s2
  have o := Δ.ok.1
  have delta_eq_difference : matrix_to_complex e j ∈ algebraic_group_decomposition.G e.H Λ ⊤ := by
    rw [← nonsing_inv_mul_cancel_left _ (matrix_to_complex e j) (unit_determinant_in_group w.1), ← cancellation_mod_three]; exact mul_mem (pred_pseudoinverse e.hH.1 w.1).1 w_of_EE_identity.1
  have cm : commutes_with_all_tovs e.sigma_on_W (Δ.a.G.map constantCoeff) (G.map constantCoeff) j := matrix_map_injective ((E.lift_factorization_existence (membership_relaxation w.1) w.2.2).1.mul_left_cancel (by
    have := w_of_EE_identity.2.2
    rw [cancellation_mod_three, Matrix.map_mul, ← Matrix.smul_mul, ← w.2.2] at this
    simp only [map_mul, Matrix.mul_assoc] at this ⊢
    exact this.symm))
  have fb : is_eisenstein_conjugate p e.H Δ.a e.sigma_on_W constantCoeff (Δ.a.G.map constantCoeff) :=
    ⟨1, by rw [unit_conjugate embed_to_r_vector hasDerivAt_product_scaled (phi_satisfies_lift E Δ)]; exact (E.K Λ).one_2 o E.prime_span_is_prime _, (one_mul _).symm⟩
  obtain ⟨z, ⟨a1, a2, a3, Y, y, rfl⟩, -⟩ := eval_theta Λ _ _ _ o _ _ _ r.φ₁ constantCoeff _ G j r.nat_poly_bound_growth_bound_predicates.1 (quotient_is_reduced E embed_to_r_vector) fb wn
    ⟨(E.gamma_in_level3_implies_L_property (.id _) delta_x_expansion_sum).1.1, fun a b c => group_mem_implies delta_eq_difference a b fun d => c (Subtype.ext d)⟩ cm
  obtain ⟨y2, h_zero_set_cover, -⟩ := ((E.K Λ).ty _ _ _ o _ _ _ _ _ E.prime_span_is_prime y.1).2 Y y
  obtain ⟨_, main_prop_holds_for_std_structure, monic_polynomial_eval⟩ := E.G
  refine ⟨z.1, z.2, Y, ⟨a1, a2, a3⟩, y, main_result_bound E embed_to_r_vector a1 ?_, delta_x_expansion_sum, cancellation_mod_three⟩
  rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (bounded_det_F y2), map_mul]
  exact mul_mem delta_eq_difference ((E.gamma_in_level3_implies_L_property (.id _) (main_prop_holds_for_std_structure.aut monic_polynomial_eval (main_prop_holds_for_std_structure.Z_satisfies_relation monic_polynomial_eval y2 (E.max_bound_bounded_arithmetic_instances_3_2 ▸ h_zero_set_cover))).2).2.2 _)
theorem existence_symmetric_decomposition {modified_derivative_sequence : derivation_extension_step3} (nb : loc_prop_forall_lambda modified_derivative_sequence e.toLoc) {combined_p_adic_implicit_function_existence : power_series_lift_step4} (eval_theta : loc_prop_forall_lambda combined_p_adic_implicit_function_existence e.toLoc) (witt_trunc_lift : ∀ P Q : triplet_structure e, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q P) (Δ : uniformizer_structure Λ P)
    (m : structure_special_element_closure_congruence P h b) (sl : e.equivalence_mod_G h h₃) {G : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)} (wn : index_type_third_coproduct p e.H e.μ Λ G) (w : e.unit_congruence_pair Λ b h₃ (G.map constantCoeff)) :
    ∃ (ξ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds Δ.m e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (κ : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) (P' : triplet_structure e), weight_condition_and_lattice_diff e.H Λ κ ∧ strict_weight_vanishing e.H e.μ κ ∧ minimal_idempotent_structure 0 Λ κ ∧
      cell_lifting_data (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ) ∧ approx_pair_polynomial_approximation_bounds_2 P P' ∧ P'.a ∈ unit_approximation_set D p 3 ∧ period_domain_seminorm_axiom_bundle P' h₃ b ∧
      rep_compatible_with_ring_map Δ.c r P' h₃ G (ξ.comp Δ.F) (κ * Δ.k.map ξ) := by
  obtain ⟨matrix_right_inverse, s1, w_of_EE_identity⟩ := inverse_transition_map E embed_to_r_vector witt_trunc_lift Δ m
  obtain ⟨ξ, κ, Y, fa, y, h_minimal_idempotent, delta_x_expansion_sum, cancellation_mod_three⟩ := existence_decomposition_factors (r := r) E embed_to_r_vector eval_theta Δ w_of_EE_identity (relation_transitive_p_adic_approximation_main (relation_symmetric_p_adic_approximation_main sl) s1) wn w
  obtain ⟨f1, f2, φ, F, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := Δ.iso
  obtain ⟨-, P₀, n, u⟩ := Δ.inverse_transition_map
  have o := Δ.ok.1
  have K := E.K Λ
  have ack_monotone_add : weight_condition_and_lattice_diff e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have z := embed_to_r_vector p 1 _ _ hasDerivAt_product_scaled E.p_in_weight_set (lift_p_exists E)
  have q := unit_conjugate embed_to_r_vector hasDerivAt_product_scaled r.nat_poly_bound_growth_bound_predicates.1
  have height_bind_le := transfer_condition_along_lift K o (E.K ⊤) (lift_trivial_congruence e u.1 f) ack_monotone_add (transformed_element_property E nb Δ φ) f2 l_fixes_vector_c bracket_mul_vec_commute_phi le_top z.2.2.1 (z.2.1 _ r.nat_poly_bound_growth_bound_predicates.1) fa
  obtain ⟨Y', hY, ty⟩ : ∃ Y', (Δ.k.map (constantCoeff.comp ξ))⁻¹ * Y * Δ.k.map constantCoeff = Y' ∧ weight_decomposition_data e.H (prod_pow_units Δ.c)
      (Ideal.span {(p : e.W)}) (constantCoeff.comp Δ.F) (constantCoeff.comp (ξ.comp Δ.F)) Y' :=
    ⟨_, rfl, taylor_eval_irrelevant_extra_data (pull K o (E.K ⊤) (lift_trivial_congruence e u.1 f) ack_monotone_add (transformed_element_property E nb Δ φ) E.prime_span_is_prime y.1 y) (prod_pow_units Δ.c).φ (prod_pow_units Δ.c).G⟩
  have one_le_y_x := E.Z_satisfies_relation u.1 ty
  have t := E.t ty
  have e1 : (κ * Δ.k.map ξ).map constantCoeff * Y' = κ.map constantCoeff * Y * Δ.k.map constantCoeff := by
    rw [← hY, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ Y, Matrix.mul_assoc _ Y]
    exact congrArg _ (mul_nonsing_inv_cancel_left (Δ.k.map (constantCoeff.comp ξ)) _ (bounded_det_F (map_weight_support_and_adic_conditions_3 ack_monotone_add _)))
  obtain ⟨P', r', v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 t.lower_tail_sup) (matrix_map_K_to_C e (h₃ * matrix_to_complex e ((κ * Δ.k.map ξ).map constantCoeff)))
  have n' : approx_pair_polynomial_approximation_bounds_2 P P' := E.trans n (relation_construction r' (by
    rw [show matrix_map_subtype e (Y'.map e.ι) = matrix_map_K_to_C e (matrix_to_complex e Y') from rfl, ← map_mul (matrix_map_K_to_C e), Matrix.mul_assoc, ← map_mul (matrix_to_complex e), e1, map_mul (matrix_to_complex e) (_ * _),
      ← Matrix.mul_assoc, ← cancellation_mod_three, map_mul (matrix_map_K_to_C e)]
    exact u) v t)
  obtain ⟨y', a', E', s, preserves_mem, on⟩ := relation_backward_direction v
  have matrix_left_inverse : (κ * Δ.k.map ξ).map constantCoeff ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
    rw [← mul_nonsing_inv_cancel_right _ (Matrix.map _ _) (bounded_det_F (E.gamma_in_level3_implies_L_property (.id _) one_le_y_x).1), e1]
    exact mul_mem (mul_mem delta_x_expansion_sum matrix_right_inverse) (E.gamma_in_level3_implies_L_property (.id _) one_le_y_x).2.1
  refine ⟨ξ, κ, _, fa.1, fa.2.1, h_minimal_idempotent, y.1, eq_substitution n' s, preserves_mem, ?_, ⟨φ, f, height_bind_le⟩, E', on, rfl⟩
  obtain ⟨-, k_leq_R_bound, F', card_le_two_pow_T, block_matrix_assembly⟩ := height_bind_le
  exact ⟨_, E.eqv_scaling.2 ⟨_, matrix_left_inverse, rfl⟩, quotient_ker_map_first (quotient_ker_map_first k_leq_R_bound _) _, mul_mem (membership_relaxation w.1) ((E.gamma_in_level3_implies_L_property (.id _) matrix_left_inverse).2.2 _), Δ.c, _, unique_representation_of_bounded_integer_structure v s, φ, _, f,
    congruence_condition_map_ring_hom card_le_two_pow_T _ q, epsilon_ratio_multiplicative w.2.2 (phi_galois_ring_map_compat block_matrix_assembly _ q)⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
