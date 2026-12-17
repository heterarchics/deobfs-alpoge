import Proofs.modular_forms_vanishing
import Proofs.galois_eigenvalue_adjoint
import Proofs.analytic_chart_zero_product
import Proofs.continuity_lie_algebra_maps
import Proofs.uniform_norm_bounds
import Proofs.derivative_eigenvector_relations
import Proofs.entrywise_matrix_regularity

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {g : sq_matrix D.n ℝ}

theorem pm_commutes_with_group_action (h : parabolic_automorphism_structure D.L g) (y : vec_2 D.n ℝ) : D.pm (g *ᵥ y) * g.map ofReal = g.map ofReal * D.pm y := by
  refine N.matrix_regularity_and_sqrt.neg_sqrt_intertwines ?_
  rw [N.matrix_regularity_and_sqrt.ad_map_eq, N.matrix_regularity_and_sqrt.ad_map_eq]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (h y).symm).trans (Matrix.map_mul (f := ofRealHom)))
theorem co_equivariance_under_fixed_point (ch : N.arc_relation_property) (h : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D g) (hx : x ∈ D.X) (e : g *ᵥ x = x) (hy : y ∈ D.X) :
    D.co x (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have a := pm_commutes_with_group_action h.1.2 x
  have b := pm_commutes_with_group_action h.1.2 y
  have c := mat_vec_mul_commutes_real_embedding g x
  rw [e] at a c
  have d := (((ch D).1 x hx).2 y hy).2.2.1.isUnit
  have d' := (((ch D).1 x hx).2 _ (h.2 y hy)).2.2.1.isUnit
  have k : (D.pm (g *ᵥ y) * D.pm x + (1 - D.pm (g *ᵥ y)) * (1 - D.pm x)) * g.map ofReal =
      g.map ofReal * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) := by
    linear_combination (norm := noncomm_ring) 2 * D.pm (g *ᵥ y) * a + 2 * b * D.pm x - a - b
  rw [data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.co, mulVec_smul]
  conv_lhs => rw [c, mulVec_mulVec _ (D.pm _), b, ← mul_nonsing_inv_cancel_right _ (g.map ofReal) d, ← k]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ d']
theorem cocycle_ray_open {e : ℕ} {κ : Type} [Fintype κ] {F : (Fin e → ℂ) → κ → ℂ} (a : AnalyticAt ℂ F 0)
    (i : Function.Injective (fderiv ℂ F 0)) (L : (Fin e → ℂ) →L[ℂ] Fin e → ℂ) (l : ∀ w, L w = w → w = 0) :
    ∃ I : Fin e → κ, 𝓝 0 ≤ (𝓝 0).map fun w j => F w (I j) - F (L w) (I j) := by
  classical
  have d := a.hasStrictFDerivAt.sub (HasStrictFDerivAt.comp (g' := fderiv ℂ F 0) (f := L) 0
    (by rw [map_zero]; exact a.hasStrictFDerivAt) L.hasStrictFDerivAt)
  obtain ⟨I, h⟩ := theta_series_lie_algebra.good_uniformization_hypotheses.finite_subset_dual_separating (fun k => ((ContinuousLinearMap.proj k).comp
    (fderiv ℂ F 0 - (fderiv ℂ F 0).comp L) : (Fin e → ℂ) →L[ℂ] ℂ).toLinearMap) fun z t =>
      l z (i (sub_eq_zero.1 (funext t))).symm
  have := (hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_pi'.1 d (I j)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun z t => h z (congrFun t))))
  simp only [Pi.sub_apply, Function.comp_apply, map_zero, sub_self] at this
  exact ⟨I, this.ge⟩

theorem fixed_point_neighborhood_convergence (ch : N.arc_relation_property) (property_N : N.structural_axioms) (galois_span : N.spectral_data_statement) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (c2 : galois_descent_framework.structure_nonempty_galois_descent_framework) (product_height : group_action_analytic_solution.m_property) : hensel_lifting_etale := by
  intro D M κ _ θ 𝒯 _ _ B V x δ i₀ o iso fx mp hd n
  have hx := o.1
  have submonoid_element_is_nonsingular := galois_descent_framework.galois_eigenvalue_adjoint_action.iff_bijective_x.1 iso
  obtain ⟨K⟩ := c2 D
  obtain ⟨J⟩ := c2 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 hx)
  obtain ⟨-, -, -, -, -, w_of_EE_identity, w_of_WEx_identity, -⟩ := le_H_plus_one_times_pi D V x o
  have delta_x_expansion_sum : ∀ v ∈ J.Ω, J.pt v ∈ D.X ∧ D.co x (J.pt v) = J.B *ᵥ v := fun v m => ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X hx ▸ (J.bij.1 v m).1, J.tochart_data_structure.co m⟩
  have delta_eq_difference : ∀ y ∈ D.X, J.A *ᵥ D.co x y ∈ J.Ω ∧ J.pt (J.A *ᵥ D.co x y) = y := fun y m => by
    obtain ⟨a, b, c⟩ := J.bij.2 y ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X hx).symm ▸ m)
    rw [show D.co x y = _ from c.symm, mulVec_mulVec, J.ad_orthogonality.1, one_mulVec]
    exact ⟨a, b⟩
  obtain ⟨integer_matrix_one, total_scale⟩ := delta_eq_difference x hx
  rw [show D.co x x = 0 by rw [data_bundle_almost_complex_lattice_automorphic.co, show D.pm x *ᵥ unit_conjugate x = 0 from N.matrix_regularity_and_sqrt.neg_sqrt_vec_ker (ad_self_zero _), mulVec_zero, smul_zero],
    mulVec_zero] at integer_matrix_one total_scale
  have sl : ∀ ξ ∈ D.slice V x, D.pm x *ᵥ ξ = ξ := by
    rintro _ ⟨-, ξ, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, pm_idempotent (X_mem_domain_of_L hx)]
  have real_to_complex : ∀ (α : sq_matrix D.n ℚ) (φ : ℂ →ₗ[ℚ] ℚ) ξ, φ ∘ ((map_to_real_x α).map ofReal *ᵥ ξ) = α *ᵥ (φ ∘ ξ) := fun α φ ξ =>
    funext fun i => by simp [map_to_real_x, mulVec, dotProduct, ← Rat.smul_def]
  have st : ∀ ξ ∈ D.slice V x, ((map_to_real_x δ).map ofReal).mulVecLin ξ ∈ D.slice V x := fun ξ m =>
    ⟨lie_algebra_galois_descent.2 fun φ => (real_to_complex δ φ ξ).symm ▸ mp.le ⟨_, lie_algebra_galois_descent.1 m.1 φ, rfl⟩, ((map_to_real_x δ).map ofReal).mulVecLin ξ, by
      have := pm_commutes_with_group_action submonoid_element_is_nonsingular.1.2 x
      rw [show map_to_real_x δ *ᵥ x = x from fx] at this
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, this, ← mulVec_mulVec, sl ξ m]⟩
  let b := (Module.finBasisOfFinrankEq ℂ _ w_of_WEx_identity).equivFun
  obtain ⟨T, hT⟩ : ∃ T : (Fin (D.product_height V x) → ℂ) →L[ℂ] vec_2 D.n ℂ, ∀ w, T w = b.symm w :=
    ⟨LinearMap.toContinuousLinearMap ((D.slice V x).subtype ∘ₗ b.symm.toLinearMap), fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin (D.product_height V x) → ℂ) →L[ℂ] Fin (D.product_height V x) → ℂ, ∀ w, T (L w) = (map_to_real_x δ).map ofReal *ᵥ T w :=
    ⟨LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ LinearMap.restrict _ st ∘ₗ b.symm.toLinearMap), fun w => by
      rw [hT, hT]; exact congrArg Subtype.val (b.symm_apply_apply _)⟩
  have t1 : ∀ w, T w ∈ D.slice V x := fun w => hT w ▸ (b.symm w).2
  have t2 : Function.Injective T := fun w w' e => b.symm.injective (Subtype.ext (by rwa [hT, hT] at e))
  let A := (LinearMap.toContinuousLinearMap J.A.mulVecLin).comp T
  have a0 : ∀ᶠ w in 𝓝 0, J.pt (A w) ∈ D.X ∧ D.co x (J.pt (A w)) = T w := (A.continuous.continuousAt.eventually
    (J.op.1.mem_nhds ((map_zero A).symm ▸ integer_matrix_one))).mono fun w m => (delta_x_expansion_sum _ m).imp_right fun e => e.trans
      ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ T w) J.ad_orthogonality.2).trans (sl _ (t1 w))))
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := K.bij.2 x hx
  obtain ⟨τ, a1, a2, a3⟩ : ∃ τ : (Fin (D.product_height V x) → ℂ) → Fin K.N → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = K.cd x ∧
      ∀ᶠ w in 𝓝 0, K.pt (τ w) = J.pt (A w) := by
    have e : ∀ y ∈ D.X, K.A *ᵥ D.co D.y₀ y = K.cd y := fun y m => by
      rw [← (K.bij.2 y m).2.2, mulVec_mulVec, K.ad_orthogonality.1, one_mulVec]
    exact ⟨fun w => K.A *ᵥ D.co D.y₀ (J.pt (A w)), ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _).comp
      ((orbit_closure_filter.coefficient_analytic ch property_N galois_span J.tochart_data_structure ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X hx).symm ▸ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V) integer_matrix_one).comp_of_eq (A.analyticAt 0) (map_zero A)),
      by simp only [map_zero, total_scale, e x hx], a0.mono fun w m => by simp only [e _ m.1, (K.bij.2 _ m.1).2.1]⟩
  have cp : ∀ {ι : Type} [Fintype ι] (R : (Fin K.N → ℂ) → ι → ℂ), AnalyticAt ℂ R (K.cd x) →
      fderiv ℂ (R ∘ τ) 0 = (fderiv ℂ R (K.cd x)).comp (fderiv ℂ τ 0) := fun R a =>
    a2 ▸ fderiv_comp 0 (a2.symm ▸ a.differentiableAt) a1.differentiableAt
  have i_two_ge_one : Function.Injective (fderiv ℂ τ 0) := fun u v e => t2 (by
    rw [← T.fderiv (x := 0), ← EventuallyEq.fderiv_eq (f₁ := (fun v => D.co x (K.pt v)) ∘ τ) ((a0.and a3).mono fun w m =>
      (congrArg _ m.2).trans m.1.2), cp _ (orbit_closure_filter.coefficient_analytic ch property_N galois_span K.tochart_data_structure hx matrix_right_inverse)]
    exact congrArg (fderiv ℂ _ (K.cd x)) e)
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D K.tochart_data_structure
  have analytic := fun k => (jet_implies _).1 (B.jet_implies k).1
  have ar : ∀ k, AnalyticAt ℂ (fun v => matrix_quadratic_form_bounds.F.proportional_entries_from θ i₀ (K.pt v) k) (K.cd x) := fun k =>
    (analytic k _ matrix_right_inverse).div (analytic i₀ _ matrix_right_inverse) (matrix_left_inverse.symm ▸ n)
  obtain ⟨f, inv_gamma_mul_eq_one⟩ := group_action_analytic_solution.p_adic_lift_bound B analytic matrix_right_inverse (matrix_left_inverse.symm ▸ n)
  have local_trivialization := analyticAt_pi_iff.2 fun p => ar (f p)
  obtain ⟨I, h⟩ := cocycle_ray_open (local_trivialization.comp_of_eq a1 a2) (by rw [cp _ local_trivialization]; exact inv_gamma_mul_eq_one.comp i_two_ge_one) L fun w e => t2 (by
    have s : T w ∈ cons_bit (V ⊓ LinearMap.ker (δ - 1).mulVecLin) := lie_algebra_galois_descent.2 fun φ => ⟨lie_algebra_galois_descent.1 (t1 w).1 φ, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, ← real_to_complex, ← hL, e, one_mulVec, sub_self]⟩
    rw [map_zero, ← sl _ (t1 w)]
    refine N.matrix_regularity_and_sqrt.neg_sqrt_vec_ker ((Submodule.span_le (p := LinearMap.ker (D.embed_right_real x).mulVecLin)).2 (Set.image_subset_iff.2 fun a m => ?_) s)
    exact (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie x _).trans ((congrArg unit_conjugate (hd a m.1 (sub_eq_zero.1 (by
      simpa only [mulVecLin_apply, sub_mulVec, one_mulVec] using LinearMap.mem_ker.1 m.2)))).trans (funext fun _ => rfl)))
  have iterated_power_tower_bounded_height_finiteness : Tendsto (fun w => J.pt (A w)) (𝓝 0) (𝓝[D.shifted_set V x] x) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa only [map_zero, total_scale, Function.comp_def] using (((J.analytic.1 _ integer_matrix_one).continuousAt.comp_of_eq A.continuous.continuousAt
      (map_zero A))).tendsto, a0.mono fun w m => (w_of_EE_identity _ m.1).2 (m.2.symm ▸ t1 w)⟩
  refine ⟨f ∘ I, h.trans ((map_congr ?_).trans_le (map_mono iterated_power_tower_bounded_height_finiteness))⟩
  filter_upwards [a0, a3, (L.continuous.tendsto' 0 0 (map_zero L)).eventually a3] with w m e e'
  have := (delta_eq_difference _ (submonoid_element_is_nonsingular.2 _ m.1)).2
  rw [co_equivariance_under_fixed_point ch submonoid_element_is_nonsingular hx fx m.1, m.2, ← hL] at this
  simp only [Function.comp_def, e, e'.trans this]
  rfl

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
