import Proofs.analytic_germ_algebra
import Proofs.determinant_eval_invariance
import Proofs.lie_algebra_ad_stability
import Proofs.lie_algebra_complexification
import Proofs.exp_conjugation_automorphism

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.Q
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.L (lie_algebra_property_instance lie_instance)
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g g' : sq_matrix D.n ℝ}

theorem map_ofReal_mul_local_invertibility_and_analytic_estimates (g g' : sq_matrix D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem map_ofReal_inverse (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← map_ofReal_mul_local_invertibility_and_analytic_estimates, e, Matrix.map_one _ ofReal_zero ofReal_one]
theorem positive_component_mul (h : uniformly_expressible_family D g) (h' : uniformly_expressible_family D g') : uniformly_expressible_family D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, L.parabolic_automorphism_structure.mul h.1.2 h'.1.2⟩, fun y m => by
    rw [← mulVec_mulVec]; exact h.2 _ (h'.2 y m)⟩
theorem co_equivariance_under_fixed_point (a : N.is_good_transform D g) (x y : vec_2 D.n ℝ) : D.co (g *ᵥ x) (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have u := (map_ofReal_preserves_property a).1
  have p := pm_intertwining_relation a
  have c := L.mat_vec_mul_commutes_real_embedding g x
  generalize g.map ofReal = G at u p c
  have q : ∀ y, G * (1 - D.pm y) = (1 - D.pm (g *ᵥ y)) * G := fun y => by rw [mul_sub, sub_mul, p, mul_one, one_mul]
  have e : D.pm (g *ᵥ y) * D.pm (g *ᵥ x) + (1 - D.pm (g *ᵥ y)) * (1 - D.pm (g *ᵥ x)) =
      G * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) * G⁻¹ := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, p, q, mul_assoc _ G, mul_assoc _ G, p, q, ← mul_assoc, ← mul_assoc, ← add_mul,
      mul_nonsing_inv_cancel_right _ _ u]
  rw [data_bundle_almost_complex_lattice_automorphic.co, data_bundle_almost_complex_lattice_automorphic.co, e, c, mulVec_mulVec (unit_conjugate x), ← p, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u,
    mulVec_smul]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
theorem co_diag_zero (x : vec_2 D.n ℝ) : D.co x x = 0 := by
  have : D.embed_right_real x *ᵥ unit_conjugate x = 0 := L.ad_self_zero _
  rw [data_bundle_almost_complex_lattice_automorphic.co, show D.pm x *ᵥ unit_conjugate x = 0 by
    rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this]; simp, mulVec_zero, smul_zero]

theorem conclusion_from_cn_and (cn : image_density_property) (product_height : group_action_analytic_solution.m_property) : integral_extension_existence := by
  intro D c y hy
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  obtain ⟨h, h', a, a', u, rfl⟩ : ∃ h h', uniformly_expressible_family D h ∧ uniformly_expressible_family D h' ∧ h * h' = 1 ∧ y = h *ᵥ D.y₀ := by
    obtain ⟨Y, -, -, e⟩ := (lie_algebra_property_instance _ _ _ D.mem).2.2.2.2.2.1 y hy
    exact ⟨_, _, L.exp_ad_preserves_data_structure D Y, ((cn D).2.1 _ (L.exp_ad_preserves_data_structure D Y)).1, mul_nonsing_inv _ (L.exp_ad_preserves_data_structure D Y).1.1, e⟩
  have u' := mul_eq_one_comm.1 u
  obtain ⟨G, g1, g2⟩ := apply_group_element_at_index c lie_algebra_property_instance lie_instance zero_mem_V
  have pb := c.op.2.2.2.2
  rw [pb] at g1 g2
  obtain ⟨m0, p0, z⟩ := c.bij.2 _ zero_mem_V
  rw [c.op.2.2.2.1 (z.trans ((co_diag_zero _).trans (mulVec_zero _).symm))] at m0 p0
  have nb := (c.op.1.eventually_mem m0).mono c.bij.1
  have analytic : ∀ f : symplectic_family_condition D, AnalyticOnNhd ℂ (fun v => f.1 (h *ᵥ c.pt v)) c.Ω := fun f =>
    (jet_implies _).1 (action_preserves_function_space c lie_algebra_property_instance lie_instance a f.2).1
  obtain ⟨t, ht⟩ : ∃ t : symplectic_family_condition D →ₐ[ℂ] analytic_at_zero_subalgebra c.N, ∀ f v, (t f).1 v = f.1 (h *ᵥ c.pt v) :=
    ⟨⟨⟨⟨⟨fun f => ⟨_, analytic f 0 m0⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : symplectic_family_condition D, E.1 = D.twisted_determinant (h'.map ofReal) := ⟨⟨_, evaluation_map_well_defined cn _⟩, rfl⟩
  have e1 : ∀ x ∈ D.X, E.1 (h *ᵥ x) * D.twisted_determinant (h.map ofReal) x = 1 := fun x m => by
    rw [hE, ← (cocycle_property cn a m).2, map_ofReal_inverse u', unit_element_one cn m]
  obtain ⟨A, _, _, R, π, good_dim, lo, eq, r, sub⟩ := local_ring_existence c.N
  have nat_poly_bound_growth_bound_predicates : ∀ k f, π.comp t E ^ k * π.comp t f = π (t (E ^ k * f)) := fun k f => by
    rw [← map_pow, ← map_mul]; rfl
  have eval_constant_coeff : ∀ f, R.ev (π.comp t f) = f.1 (h *ᵥ D.y₀) := fun f => (r _).1.trans ((ht f 0).trans (by rw [p0]))
  refine ⟨A, _, _, R, π.comp t, π.comp t E, h.map ofReal * c.B, G * h'.map ofReal, good_dim, lo, ?_, ?_,
    (eval_constant_coeff E).trans_ne (left_ne_zero_of_mul_eq_one (e1 _ zero_mem_V)), fun f => ⟨eval_constant_coeff f, ?_⟩, fun k f w hw => ?_, fun g i e => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ c.B, map_ofReal_inverse u', Matrix.one_mul, g1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.B, g2, ← mul_assoc, pm_intertwining_relation a.1, mul_assoc, map_ofReal_inverse u, mul_one]
  · rw [← map_zero π]
    refine (eq _ _).trans ⟨fun s x m => ?_, fun s => nb.mono fun v m => (ht f v).trans (s _ (a.2 _ m.1))⟩
    have := (analytic f).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected m0
      (s.mono fun v e => (ht f v).symm.trans e) (c.bij.2 _ (a'.2 x m)).1
    beta_reduce at this
    rwa [(c.bij.2 _ (a'.2 x m)).2.1, mulVec_mulVec, u, one_mulVec] at this
  · simp only [nat_poly_bound_growth_bound_predicates]
    rw [show (R.ideal_map_preservation fun i => π (t (E ^ k * f i))) = π.mapMatrix (of fun i => Fin.cons (t (E ^ k * f i))
      fun p => indicator_vec p (t (E ^ k * f i))) from Matrix.ext fun i j => Fin.cases rfl (fun p => (r _).2 p) j, ← AlgHom.map_det]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ ((ev v).map_det _).symm))
    have s := product_eval_with_scaling c lie_algebra_property_instance lie_instance a m.1 (action_preserves_function_space c lie_algebra_property_instance lie_instance a (E ^ k).2).1 fun i => (f i).2.1
    have s' : taylor_determinant c (fun i x => (E ^ k).1 (h *ᵥ x) * (f i).1 (h *ᵥ x)) (c.pt v) = ((ev v).mapMatrix (of fun i =>
        Fin.cons (t (E ^ k * f i)) fun p => indicator_vec p (t (E ^ k * f i)))).det := congrArg det (Matrix.ext fun i j =>
      Fin.cases (ht (E ^ k * f i) v).symm (fun p => congrArg₂ (fun F w => fderiv ℂ F w (Pi.single p 1))
        (funext (ht (E ^ k * f i))).symm m.2) j)
    rw [← s']
    rw [← hw] at s
    change _ = (E.1 (h *ᵥ c.pt v) ^ k) ^ (c.N + 1) * _ at s
    change E.1 (h *ᵥ c.pt v) ^ ((c.N + 1) * k + 1) * w.1 (h *ᵥ c.pt v) = _
    rw [pow_succ, mul_comm _ k, pow_mul, mul_right_comm, ← s, mul_assoc, mul_comm (D.twisted_determinant _ _), e1 _ m.1, mul_one]
  · have b := positive_component_mul (positive_component_mul a' (submonoid_element_is_nonsingular i)) a
    have hg : ∀ x, h *ᵥ (h' * map_to_real_x g * h) *ᵥ x = map_submodule_by_linear D g (h *ᵥ x) := fun x => by
      rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; rfl
    have f_i_nonzero : (h' * map_to_real_x g * h) *ᵥ D.y₀ = D.y₀ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show map_to_real_x g *ᵥ h *ᵥ D.y₀ = _ from e, mulVec_mulVec, u', one_mulVec]
    have delta_x_expansion_sum : ∀ x ∈ D.X, D.twisted_determinant ((h' * map_to_real_x g * h).map ofReal) x =
        E.1 (map_submodule_by_linear D g (h *ᵥ x)) * D.twisted_determinant (le_pow_base_bound g) (h *ᵥ x) * D.twisted_determinant (h.map ofReal) x := fun x m => by
      rw [map_ofReal_mul_local_invertibility_and_analytic_estimates, map_ofReal_mul_local_invertibility_and_analytic_estimates, (cocycle_property cn a m).2, (cocycle_property cn (submonoid_element_is_nonsingular i) (a.2 x m)).2, hE, map_of_real_equals_embedding]; rfl
    rw [show G * h'.map ofReal * le_pow_base_bound g * (h.map ofReal * c.B) = G * ((h' * map_to_real_x g * h).map ofReal * c.B) by
      simp only [map_ofReal_mul_local_invertibility_and_analytic_estimates, map_of_real_equals_embedding, Matrix.mul_assoc]]
    generalize h' * map_to_real_x g * h = s at b hg f_i_nonzero delta_x_expansion_sum
    have monomial_eval_polynomial_representation_degree : c.B * (G * (s.map ofReal * c.B)) = s.map ofReal * c.B := by
      have := pm_intertwining_relation b.1 D.y₀
      rw [f_i_nonzero] at this
      rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← this, Matrix.mul_assoc, pb]
    generalize G * (s.map ofReal * c.B) = T at monomial_eval_polynomial_representation_degree
    obtain ⟨ψ, s1, s2⟩ := sub T
    refine ⟨ψ, s1, fun k f f' eval_shifted => ?_⟩
    rw [nat_poly_bound_growth_bound_predicates, nat_poly_bound_growth_bound_predicates, s2, ← map_smul]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ (congrArg (T.det ^ k * ·) (ht _ (T *ᵥ v))).symm))
    obtain ⟨-, q_bracket_bound, pm_identity⟩ := c.bij.2 _ (b.2 _ m.1)
    have ev_negation_identity := co_equivariance_under_fixed_point b.1 D.y₀ (c.pt v)
    rw [f_i_nonzero, ← pm_identity, ← (c.bij.2 _ m.1).2.2, m.2, mulVec_mulVec, ← monomial_eval_polynomial_representation_degree, ← mulVec_mulVec] at ev_negation_identity
    have delta_eq_difference := twisted_discriminant c lie_algebra_property_instance lie_instance b m.1 (A := T) (by
      rw [Matrix.mul_assoc, monomial_eval_polynomial_representation_degree, ← Matrix.mul_assoc, ← pm_intertwining_relation b.1, Matrix.mul_assoc])
    rw [delta_x_expansion_sum _ m.1] at delta_eq_difference
    rw [← c.op.2.2.2.1 ev_negation_identity, q_bracket_bound, hg]
    change E.1 (h *ᵥ c.pt v) ^ k * f'.1 (h *ᵥ c.pt v) = T.det ^ k * (E.1 (map_submodule_by_linear D g (h *ᵥ c.pt v)) ^ k * f.1 (map_submodule_by_linear D g (h *ᵥ c.pt v)))
    rw [eval_shifted, transcendence_flatness_framework.e_is_idempotent, mul_div_assoc', div_eq_iff (pow_ne_zero _ (eval_nonvanishing cn i (a.2 _ m.1))),
      show E.1 (h *ᵥ c.pt v) = T.det * E.1 (map_submodule_by_linear D g (h *ᵥ c.pt v)) * D.twisted_determinant (le_pow_base_bound g) (h *ᵥ c.pt v) by
        linear_combination T.det * E.1 (map_submodule_by_linear D g (h *ᵥ c.pt v)) * D.twisted_determinant (le_pow_base_bound g) (h *ᵥ c.pt v) * e1 _ m.1 - E.1 (h *ᵥ c.pt v) * delta_eq_difference]
    ring

end almost_complex_lattice_automorphic.transcendence_flatness_framework.Q
