import Proofs.inductive_fiber_predicates
import Proofs.matrix_coproduct_lift

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
noncomputable section
namespace automorphic_transfer_framework.function_class_existence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Module
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (filtered_module_data)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {σ : ℂ ≃+* ℂ} {T : transfer_structure_transfer_structure_congruence D} {T' : transfer_structure_transfer_structure_congruence D'} {P : transfer_structure_transfer_structure_congruence E}
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem _root_.diophantine_height_bound.section_property {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (S : zeta_measure_structure) : diophantine_height_bound.algebraic_point_property infinite_place_coefficient_data S := by
  refine fun g => good_triples_height.holds_for_all_matrices.mono (lb.good g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 ad_J_is_idempotent_cubed B => ?_
  obtain ⟨mul_e2_eq_self, al⟩ := (S.C B.D).base M M0 ad_J_is_idempotent_cubed
  obtain ⟨h_q, z0, f_i_nonzero⟩ := algebraic_fixed_point (theta_series_lie_algebra.iff_is_algebraic.1 (theta_series_lie_algebra.reciprocal_even_square_is_algebraic M0)) al
  obtain ⟨ζ, z, f⟩ := algebraic_fixed_point z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := f_i_nonzero σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.galois_equivariance g r M M0 hg.p_adic_main_theorem σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 ad_J_is_idempotent_cubed s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := relation_composition_proportionality_valuation_and_cocycle_theory 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := pairwise_product_proportional_iff (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.spectrum_ncard h.2.1.1) (mul_e2_eq_self.model.ne _ h.2.1.2)
    (relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, eta2_over_eta3_cubed, e'⟩ := (mul_e2_eq_self.sep p c2.2.1 _ h.2.1.2).1 h2
  have coordinate_cell : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, matrix_quadratic_form_bounds.rational_theta_series M (theta_series_lie_algebra.delta_i T) = fun k => theta_series_lie_algebra.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have iterated_power_tower_bounded_height_finiteness : theta_series_lie_algebra.delta_i w = theta_series_lie_algebra.delta_i T := by
    rw [(((a.l.orbit_stabilizer_axioms_2 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair]
  obtain ⟨v, m1, abs_le_one_cases⟩ := modular_triple_existence a.G hg ad_J_is_idempotent_cubed s1 (τ := theta_series_lie_algebra.delta_i x.1) (τ' := theta_series_lie_algebra.delta_i x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine relation_trans_bounded_dependence_structure (y := matrix_quadratic_form_bounds.rational_theta_series M (theta_series_lie_algebra.delta_i T)) ?_ ?_
    · rw [coordinate_cell _ hx.1, coordinate_cell _ c1.2.1]; exact proportional_map _ c1.2.2
    · rw [← iterated_power_tower_bounded_height_finiteness, coordinate_cell _ g2.1, coordinate_cell _ h.2.1.1, e]; exact proportional_map _ ((((a.b.ps_val_galois g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨is_special_set_automorphic_transfer_framework, t1, t2⟩ := y.field_automorphism_transfer_instance g _ _ _ B.pi_single_one_degree_bound
  obtain ⟨u1, double_poly_map, -⟩ := t2 σ _ _ v m1 abs_le_one_cases
  obtain ⟨z', double_submodule_via_product, galois_division_valuation, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.shifted_value x) (maps_into_E_X hx)
  have transfer_integral_closure := ((y.m0 _ (transfer_from_class (S.C B.D)) σ _ _ u m).2.2.1 δ (set_antitone_in_M ad_J_is_idempotent_cubed eta2_over_eta3_cubed)).1
  rw [← e'] at transfer_integral_closure
  exact height_prod_le y B.prod_card_bound (P := transfer_from_class (S.C B.E)) (y.embed_to_r_vector g _ _ _ B.pi_single_one_degree_bound is_special_set_automorphic_transfer_framework t1 _ _) (y.pc _ _ _ (S.C B.D)) double_poly_map transfer_integral_closure galois_division_valuation
end automorphic_transfer_framework.function_class_existence
end
