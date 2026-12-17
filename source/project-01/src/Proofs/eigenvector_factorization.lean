import Proofs.height_bound_galois_lift
import Proofs.generic_nonvanishing_residual
import Proofs.scheme_section_evaluation_4
import Proofs.scheme_spec_valuation
import Proofs.gaussian_class_analytic
import Proofs.teichmuller_polarization
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.generic_nonvanishing_and_algebraic_independence
open CategoryTheory AlgebraicGeometry Filter Matrix ring_automorphism_lifting.K matrix_quadratic_forms_2 matrix_quadratic_forms_2.homogeneous_vanishing_height matrix_quadratic_forms_2.field_jacobian_criterion_main

theorem step_5a17_reduction {G : ℕ} {W : Matrix (Fin G) (Fin G) ℂ} (sg : symmetric_positive_definite_imaginary W) : ∃ (π : V (Fin G) ≃L[ℝ] (Fin G → ℂ)) (Y : (Fin G → ℂ) → extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4 → ℂ), Differentiable ℂ Y ∧
    (∀ b, evaluate_period_matrix W b ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ evaluate_period_matrix W b = s • Y (π b)) ∧ ∀ a, ∃ b, evaluation_2 4 W a = evaluate_period_matrix W b := by
  obtain ⟨Λ, -, joint_vanishing_ideal⟩ := group_action_lifting.T.exists_perfect_closure_with_property sg
  obtain ⟨π, hπ⟩ := sg.lift_equiv_from_images
  have option_elim_selector : ∀ v, evaluate_period_matrix W v = to_int_finsupp 4 W v := fun v => _root_.funext (theta_shift_identity_matrix_quadratic_forms_2 sg _)
  have inv_fun_decode : ∀ v, evaluate_period_matrix W v ≠ 0 := fun v => nonvanishing_of_nonzero_coefficients sg ⟨2, rfl⟩ four_ne_zero (((4 : ℕ) : ℝ) • v)
  exact ⟨π, discrete_gaussian_lattice 4 W, joint_vanishing_ideal.diff, fun v => ⟨inv_fun_decode v, _, left_ne_zero_of_smul (((option_elim_selector v).trans (sg.gaussian_power_formula 4 v)).symm.trans_ne (inv_fun_decode v)), ((option_elim_selector v).trans (sg.gaussian_power_formula 4 v)).trans (by rw [hπ])⟩,
    fun a => ⟨((4 : ℕ) : ℝ)⁻¹ • a, congrArg (evaluation_2 4 W) (smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero) a).symm⟩⟩

theorem generic_fiber {K : intermediate_field_Q_abelian_variety_classification} {A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme K} {e : Q →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ lattice_reindexing_linear_maps.finite_cover_structure.low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e} (t : lattice_reindexing_linear_maps.finite_cover_structure.periodicity_data_structure (to_algebra_object A) Ω j) :
    ∃ (L : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (q : (Fin g → ℂ) → Prop), Function.Surjective L ∧ (∀ᶠ w in residual _, q w) ∧
      ∀ a, q (L a) → ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (j a).additive_spec_hom_left_component ⁻¹ᵁ O := by
  obtain ⟨U, t₀, u, N, x, dt, hj⟩ := t.exp
  obtain ⟨π, hπ⟩ := t.sg.lift_equiv_from_images
  have := int_to_rat_coe
  have := A.proper
  refine ⟨(N.mulVecLin.restrictScalars ℝ).comp π.toLinearEquiv.toLinearMap, _, Function.Surjective.comp (g := N.mulVec) (theta_abelian_variety_heights.P.spec_lattice_torus.posdef_matrix_surjectivity dt) π.surjective,
    gen A.toOver.hom (e.comp (algebraMap K Q)) (fun w => (u w).additive_spec_hom_left_component) (fun P h => (x.surj (Additive.ofMul (Over.homMk P h))).imp fun w r => congrArg axiom_bundle.valuation_ring_structure.additive_spec_hom_left_component r)
      (fun w U s => axiom_bundle.ev (u w).additive_spec_hom_left_component U s) (fun w U s h => ?_) (fun U s => x.c_prime_is_valid U s), fun a h => ?_⟩
  · exact (show axiom_bundle.ev (u w).additive_spec_hom_left_component U s = theta_abelian_variety_heights.P.dual_transcendence_basis_transcendence_bounded_freeness.ev _ h s from dif_pos h).symm ▸ theta_abelian_variety_heights.P.dual_transcendence_basis_transcendence_bounded_freeness.ev_nonzero _ h s
  · rw [hj, ← hπ]
    exact h
end theta_abelian_variety_heights.P.generic_nonvanishing_and_algebraic_independence

open theta_abelian_variety_heights.P.generic_nonvanishing_and_algebraic_independence ring_automorphism_lifting.K matrix_quadratic_forms_2 matrix_quadratic_forms_2.field_jacobian_criterion_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main in
theorem theta_abelian_variety_heights.P.val_compatibility (snd : theta_abelian_variety_heights.subgroup_order_bound) (pl : bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.embedding_structure_sieve_bilinear_intersection_axioms) : theta_abelian_variety_heights.iteration_data_exists := by
  intro K _ A m c s f n n0 fr dep add eqn
  let _ := s.e.toAlgebra
  obtain ⟨χ, up, h1, h2, h3⟩ := snd K A m c s
  obtain ⟨π, Y, d, hY, hp⟩ := step_5a17_reduction s.ex_mem_degree_sum.sg
  obtain ⟨L, q, antisymmetric_bilinear_form, hq, hL⟩ := generic_fiber s.emb.tr
  have := int_to_rat_coe
  obtain ⟨z, ⟨z0, integer_iterate⟩, int_matrix_to_rat_bilinear_form_shift_operator⟩ := both (L.comp (χ.comp π.symm.toLinearEquiv.toLinearMap)) (antisymmetric_bilinear_form.comp (h2.comp π.symm.surjective))
    (is_unit_of_is_unit_submodule theta_abelian_variety_heights.Q (Y := fun z => Y z ∘ f) (fun i => differentiable_pi.1 d (f i)) fun P k h z => fr P k h fun a => by
      obtain ⟨b, e⟩ := hp a
      obtain ⟨-, r, -, e'⟩ := hY b
      rw [e, e']
      exact (scale_gl_by_unit h r (Y (π b) ∘ f)).trans (mul_eq_zero_of_right _ (z _))) hq
  obtain ⟨-, r, poly_f, e⟩ := hY (π.symm z)
  rw [π.apply_symm_apply] at e
  obtain ⟨ξ, hξ⟩ := (pl K ℂ A (lift_to_extended_index K)).2.2.1 (s.j (χ (π.symm z))) (hL _ int_matrix_to_rat_bilinear_form_shift_operator)
  have e' : image_of_e_as_finset (evaluate_period_matrix s.W) f (π.symm z) = fun i => (Y z ∘ f) (some i) / (Y z ∘ f) none := funext fun i =>
    (congrArg₂ (· / ·) (congrFun e _) (congrFun e _)).trans (mul_div_mul_left _ _ poly_f)
  exact ⟨{
    p := evaluate_period_matrix s.W
    down := s.j.comp χ.toAddMonoidHom
    up := up
    f := f
    le := s.le
    ne := n0
    p_ne_zero_padic_valuation_properties := fun b => (hY b).1
    down_up := h1
    decomposition_mono := fun σ h => (h3 σ h).1
    decomp_closed_sub := fun σ h => (h3 σ h).2.1
    nonvanishing_at_points := fun σ h => (h3 σ h).2.2.1
    decomposition_prop := fun σ h => (h3 σ h).2.2.2
    period_matrix_algebraicity_bound_instance := add
    dependent := dep
    equations := eqn
    build_monic_poly := ⟨π.symm z, ξ, (congrFun e _).trans_ne (mul_ne_zero poly_f z0), e'.symm ▸ integer_iterate, hξ⟩ }⟩
