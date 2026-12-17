import Proofs.cyclotomic_height_bounds
import Proofs.algebraic_closure_countability_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_flatness_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.transcendence_flatness_framework hiding vanishing_ideal_cone_geometry
open almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant SL determinant_cross_symmetry nonvanishing_jacobian_condition relation_M_transitive relation_M_symmetric congruent_mod_N_refl approx_cong_mul approx_cong_of_dvd)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in eval_map_eq_ev)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open scoped IntermediateField

theorem lie_theorem_main (kf : fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclotomic_field_properties) (g : fast_growing_bounds_algebraic.transcendence_flatness_framework.scaling_existence_property) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (wz : nonvanishing_jacobian_condition) (pc : transfer_structure_congruence.expressible_by_small_circuit)
    (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) : fast_growing_bounds_algebraic.transcendence_flatness_framework.m_def_14 := fun F D C R k hI derive_transcendence_axioms_from_chain => by
  obtain ⟨sd, -, zeta, -, c, k₀, z, y, w, -, hq, -, -⟩ := hI
  obtain ⟨θ, a1, i_two_ge_one, e⟩ := (kf R sd.1).2.2.2
  have epsilon_M : is_admissible_algebraic_number C θ := ⟨i_two_ge_one, e.ge (IntermediateField.subset_adjoin ℚ {z : ℂ | fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R z} zeta)⟩
  have H := (g D C c k₀ w R z θ hq epsilon_M e.ge).2.2
  have B := (C.base 3 three_pos dvd_rfl).1
  have ceil_t_pow : ∀ γ x, D.twisted_determinant γ x ^ k = D.twisted_determinant γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.tag_of 3, ∀ x ∈ D.X, D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.tag_of 3, ∀ x ∈ D.X, D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k = D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((derive_transcendence_axioms_from_chain i).2 γ a x b).symm.trans ((componentwise_preserves_property w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, coefficient_true_branch C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ zero_mem_V)
    obtain ⟨I, hI⟩ : ∃ I, almost_complex_lattice_automorphic.transfer_structure_congruence.taylor_determinant c (coefficient_true_branch C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ zero_mem_V).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, coefficient_true_branch C i₀ x ^ d * coefficient_true_branch C i x = a := fun i => by
      have f := bounded_fn_mul (power_preserves_property_diagonalization_polynomial_relations (componentwise_preserves_property w i₀) d) (componentwise_preserves_property w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← integer_cast_bound_at_level, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), solution_constraints.hom_preserves_smul a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((scalar_factor_pulls_from_vandermonde c hc ce cn (F := coefficient_true_branch C ∘ I) zero_mem_V
      (power_preserves_property_diagonalization_polynomial_relations (componentwise_preserves_property w i₀) d).1.1 fun _ => (componentwise_preserves_property w _).1.1).symm.trans ((sum_family_eventually_eq c (F' := fun l _ => a (I l)) (fun l => ha _)
        zero_mem_V).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := apply_group_element_at_index c hc ce zero_mem_V
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.filter_add_step D.y₀)ᵀ * transpose_relation D.L ℂ * 1 = 0 := matrix_bilinear_form_injective fun u v => by
      rw [← group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_matrix_repr, ← group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (metric_det_is_unit (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, e2]
  refine ⟨θ, a1, i_two_ge_one.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (transfer_structure_congruence.transfer_from_class C) (transfer_structure_congruence.transfer_from_class C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, inv_apply_2⟩ := C.inv _ _ _ _ m
  have c1 : transfer_structure_congruence.approx_sequence u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : transfer_structure_congruence.approx_sequence v := (C.wf _ _ _ _ m').2.2.2.1
  have := transfer_structure_congruence.adjoint_map_commutes (v := fun _ => 1) fun N p => transfer_structure_congruence.commutativity_of_invertible_product (inv_apply_2 N p)
  rw [transfer_structure_congruence.approx_to_adic_matrix_mul, transfer_structure_congruence.one_in_subgroup] at this
  obtain rfl : β = β' := transfer_structure_congruence.matrix_cast_injective (by
    rw [← mul_one (transfer_structure_congruence.mod_p_map β), ← this, ← mul_assoc, ← (transfer_structure_congruence.equiv_iff_rational_matrix_eq c1 c2).1 l, (transfer_structure_congruence.equiv_iff_rational_matrix_eq c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, congruent_mod_N_refl⟩
  rw [ceil_t_pow, ceil_t_pow, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end fast_growing_bounds_algebraic.transcendence_flatness_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
