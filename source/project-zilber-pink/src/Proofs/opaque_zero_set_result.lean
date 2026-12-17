import Proofs.galois_twist_covering
import Proofs.theta_automorphic_forms
import Proofs.lie_algebra_symplectic_extension
import Proofs.complex_action_decomposition

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (multiplicative_submultiplicative g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem opaque_main_result_zero_set (H : derivation_basis_structure) (st : power_existence_for_subgroups) (coefficient_true_branch : quadratic_form_norm_bound_matrix_quadratic_form_bounds) (transfer_integral_closure : orbit_stabilizer_axioms) (bound_iterated : germ_valuation_axioms) (hb : measurable_bounded_measurable_bounded_integrability) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) : zero_set_characterization_siegel_parabolic_covering H := by
  intro g n M c 𝒯 G D Γ h hh
  obtain ⟨f, hf, e⟩ := signed_divisors.zero_locus_correspondence_theta_automorphic_forms H st coefficient_true_branch bound_iterated decomposition_preserved_under_polynomial_op G (hb g _ M c 𝒯 G) D (Γ := Γ) (tower_fixed_subgroup := tower_fixed_subgroup H Γ n) (fun _ a => a.1.1)
    (fun γ₀ a x => by simpa only [Int.cast_zero, zero_smul] using adjoin_set_from_b (n := n) H a x) hh
  refine ⟨f, hf, fun p hp => (e p hp).trans (exists_congr fun γ => and_congr_right fun a => ?_)⟩
  obtain ⟨x, t, k⟩ := hat_predicate H decomposition_preserved_under_polynomial_op a hp
  have m := (projection_reconstruction_property H decomposition_preserved_under_polynomial_op hp).1
  exact (relation_at_zero hh ((theta_equivalence_via_translation H transfer_integral_closure D (H.action_preserves_parabolic a.1.1 m) (projection_reconstruction_property H decomposition_preserved_under_polynomial_op x).1).2 ⟨1, one_mem _, t, by
    rw [poly_q.gl_rep_one H.choice_q_H_pi_bound, k, shift_additive_siegel_parabolic_covering_2 H a.1.1 m]⟩)).symm

theorem opaque_main_result_conditional (f_i_nonzero : height_machine_full_bundle) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (chart_existence_3 : chart_existence_theta_series_lie_algebra)
    (analytic_range_cont : analytic_range_containment) (tr : transfer_principle_theta_series_lie_algebra) (bound_iterated : germ_valuation_axioms) (go : base_data_existence_prop) (hb : measurable_bounded_measurable_bounded_integrability) (mu' : symmetric_sub_algebra_nonempty) (weighted_matrix_sum : transcendence_rank_stratification_properties) (al : spectral_dimension_formula) (main_bounded_result : main_conjecture_unfolded) : conditional_proposition :=
  have H : derivation_basis_structure := ⟨f_i_nonzero.gram_det_bounds, f_i_nonzero.diff_order_2, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩
  main_construction_conditional H (automorphic_form_characterization_under_h2 f_i_nonzero.gram_det_bounds) transfer_integral_closure f_i_nonzero galois_analytic_div tr bound_iterated go hb mu' weighted_matrix_sum al main_bounded_result (main_result_conclusion_3 f_i_nonzero m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure galois_analytic_div stabilizer_axioms chart_existence_3 analytic_range_cont bound_iterated hb)
    (opaque_main_result_zero_set H f_i_nonzero.power_existence_subgroups f_i_nonzero.quad_norm_bound transfer_integral_closure bound_iterated hb (automorphic_form_characterization_under_h2 f_i_nonzero.gram_det_bounds))

end theta_series_lie_algebra.siegel_parabolic_covering
