import Proofs.transfer_structure_congruence
import Proofs.bounded_function_subalgebra
import Proofs.bordered_matrix_killing_form
import Proofs.equivariant_homomorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.Ab
open Matrix Complex Filter Topology automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {y : vec_2 D.n ℝ} {g : sq_matrix D.n ℝ} {v : Fin c.N → ℂ}

theorem pm_y0_idempotent (h : y ∈ D.X) (x : vec_2 D.n ℂ) : D.pm y *ᵥ D.pm y *ᵥ x = D.pm y *ᵥ x := group_action_analytic_solution.polynomial_data_structure.pm_fixes_neg_I_eigenvector (group_action_analytic_solution.polynomial_data_structure.J_pm_eigenvalue (scaled_y0 h) x)
theorem commutation_map_vector (a : N.is_good_transform D g) (y : vec_2 D.n ℝ) : g.map ofReal * D.embed_right_real y = D.embed_right_real (g *ᵥ y) * g.map ofReal := by
  have := congrArg ofRealHom.mapMatrix (a.2 y)
  rw [map_mul, map_mul] at this
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_complex_lifts_real, L.ad_complex_lifts_real]
  exact this
theorem map_ofReal_preserves_property (a : N.is_good_transform D g) : N.is_good_transform D (g.map ofReal) :=
  ⟨(isUnit_iff_isUnit_det _).1 (((isUnit_iff_isUnit_det g).2 a.1).map ofRealHom.mapMatrix), fun x => by
    rw [group_action_analytic_solution.polynomial_data_structure.complex_decomposition_real_imag x, mulVec_add, mulVec_smul, ← L.mat_vec_mul_commutes_real_embedding, ← L.mat_vec_mul_commutes_real_embedding, ad_eq_linear_map, ad_eq_linear_map, map_add, map_add, map_smul, map_smul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg₂ (· + I • ·) (commutation_map_vector a _) (commutation_map_vector a _)⟩
theorem pm_intertwining_relation (a : N.is_good_transform D g) (y : vec_2 D.n ℝ) : g.map ofReal * D.pm y = D.pm (g *ᵥ y) * g.map ofReal := by
  simp only [data_bundle_almost_complex_lattice_automorphic.pm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, commutation_map_vector a, (SemiconjBy.pow_right (commutation_map_vector a y) 2).eq]
theorem commutation_lift_to_field (R : Type) [Field R] [CharZero R] {α : sq_matrix D.n ℚ} {γ δ : gl_int D.n} (e : int_vec_to_rat δ * α = α * int_vec_to_rat γ) :
    gl_int_to_matrix_R R δ * α.map (Rat.cast : ℚ → R) = α.map (Rat.cast : ℚ → R) * gl_int_to_matrix_R R γ := by
  have k : ∀ γ : gl_int D.n, (Rat.castHom R).mapMatrix (int_vec_to_rat γ) = gl_int_to_matrix_R R γ := fun γ => Matrix.ext fun i j => Rat.cast_intCast _
  have := congrArg (Rat.castHom R).mapMatrix e
  rw [map_mul, map_mul, k, k] at this
  exact this

include hc ce
theorem apply_group_element_at_index (h : y ∈ D.X) : ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * (D.pm y * c.B) = 1 ∧ D.pm y * c.B * G = D.pm y := by
  obtain ⟨F, hF⟩ := (D.pm y * c.B).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e =>
    c.op.2.2.2.1 ((group_action_analytic_solution.polynomial_data_structure.trans hc ce zero_mem_V h (group_action_analytic_solution.bordered_matrix_and_killing_form.mulvec_KB_eq_neg_I_smul c w) ((mulVec_mulVec _ _ _).trans e)).trans (mulVec_zero _).symm))
  have e : ∀ w, F (D.pm y *ᵥ c.B *ᵥ w) = w := fun w => by rw [mulVec_mulVec]; exact LinearMap.congr_fun hF w
  refine ⟨LinearMap.toMatrix' F * D.pm y, ext_iff_mulVec.2 fun w => ?_, ext_iff_mulVec.2 fun x => ?_⟩
  · simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, pm_y0_idempotent h, e, one_mulVec]
  · obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (group_action_analytic_solution.polynomial_data_structure.det_nonzero_one_point hc ce zero_mem_V h).isUnit) x
    obtain ⟨w, a⟩ := group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c hc ce z
    have : D.pm y *ᵥ x = D.pm y *ᵥ c.B *ᵥ w := by
      rw [← hz]
      simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub, pm_y0_idempotent h, a, sub_self, add_zero]
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, this, e]

theorem lam (h : v ∈ c.Ω) (w : Fin c.N → ℂ) :
    D.pm (c.pt v) *ᵥ unit_conjugate (fderiv ℝ c.pt v w) = I • D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (metric_det_is_unit (D := D))) (dotProduct_eq _ _ fun u => ?_)
  rw [dotProduct_comm, dotProduct_comm _ u, ← toBilin'_apply', ← toBilin'_apply']
  change group_action_analytic_solution.bordered_matrix_and_killing_form.fixed_subfield_def D _ _ = group_action_analytic_solution.bordered_matrix_and_killing_form.fixed_subfield_def D _ _
  rw [map_smul, group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, group_action_analytic_solution.bordered_matrix_and_killing_form.pair_height_add c hc ce h (group_action_analytic_solution.polynomial_data_structure.J_eigenvalue (scaled_y0 (c.bij.1 v h).1) u), smul_eq_mul]

theorem shift_deriv (a : uniformly_expressible_family D g) (h : v ∈ c.Ω) {G : Matrix (Fin c.N) (Fin D.n) ℂ} (e : G * (D.pm (g *ᵥ c.pt v) * c.B) = 1) :
    HasFDerivAt (fun v => c.cd (g *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  have m := fun x (hx : x ∈ c.Ω) => a.2 _ (c.bij.1 x hx).1
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.analytic.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (F.restrictScalars ℝ) _).comp
      (group_action_analytic_solution.analytic_matrix_valued_functions.analytic_at_coe_map hc ce zero_mem_V (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v
    (c.analytic.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w)
  rw [e2, double_poly_map, L.mat_vec_mul_commutes_real_embedding, mulVec_mulVec, ← pm_intertwining_relation a.1, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]

theorem tau_difference_formula (a : uniformly_expressible_family D g) : DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v h =>
  let ⟨_, e, _⟩ := apply_group_element_at_index c hc ce (a.2 _ (c.bij.1 v h).1)
  (shift_deriv c hc ce a h e).differentiableAt.differentiableWithinAt

include c in
theorem action_preserves_function_space (h : uniformly_expressible_family D g) {f : vec_2 D.n ℝ → ℂ} (m : f ∈ D.tempered_analytic_functions) : (fun y => f (g *ᵥ y)) ∈ D.tempered_analytic_functions := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (boolean_component_weight : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v boolean_component_weight).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(analytic_on_chart_iff c).2 ((((analytic_on_chart_iff c).1 a).comp (tau_difference_formula c hc ce h) fun v boolean_component_weight => (mm v boolean_component_weight).1).congr
    fun v boolean_component_weight => congrArg f (mm v boolean_component_weight).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem fiber_set_bounded_dependence_structure (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) (cm : commutant_extension_with_group_action) : SL := fun D α h => by
  have a : uniformly_expressible_family D (map_to_real_x α) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.equiv_implies_bijective_and_image_containment h).1.1),
    L.hom_equivariance_of_ad h.2.2⟩, h.2.2.2⟩
  have q : (map_to_real_x α).map ofReal = α.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun i j => ofReal_ratCast _
  have u := map_ofReal_preserves_property a.1
  have z := fun y hy => (cn D).1 _ u y hy _ (((cn D).2.1 _ a).2 y hy)
  rw [q] at u z
  refine ⟨fun M p => ?_, fun c y hy => ⟨(z y hy).1, AnalyticAt.pi fun p => ?_, fun e => ?_⟩⟩
  · obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
    obtain ⟨M', p', -, b⟩ := (cm D D α h).2 M p
    refine ⟨M', p', fun k f m => ⟨membership_preserved_on_X (action_preserves_function_space c hc ce a ((symplectic_family_condition D).mul_mem m.1 ((symplectic_family_condition D).pow_mem
      (evaluation_map_well_defined cn (α.map (Rat.cast : ℚ → ℂ))⁻¹) k))) fun y hy => ?_, fun γ i y hy => ?_⟩⟩
    · have e := (z y hy).2.1 (α.map (Rat.cast : ℚ → ℂ))⁻¹
      rw [nonsing_inv_mul _ u.1, unit_element_one cn hy] at e
      beta_reduce
      rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
    · obtain ⟨δ, i', e⟩ := b γ i
      have e1 := (z y hy).2.1 (integer_cast_bound_at_level D δ)
      have e2 : map_to_real_x α *ᵥ multiplicative_action_instance γ y = multiplicative_action_instance δ (map_to_real_x α *ᵥ y) :=
        (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (commutation_lift_to_field ℝ e).symm).trans (mulVec_mulVec _ _ _).symm)
      rw [show integer_cast_bound_at_level D δ * _ = _ * integer_cast_bound_at_level D γ from commutation_lift_to_field ℂ e, (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) hy).2.1] at e1
      beta_reduce
      rw [e2, m.2 δ i' _ (a.2 y hy), ← integer_cast_bound_at_level, ← integer_cast_bound_at_level, ← mul_div_assoc, div_eq_div_iff
        (pow_ne_zero _ (z _ (group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) hy)).1) (pow_ne_zero _ (z y hy).1), mul_right_comm, ← mul_pow, ← e1,
        mul_pow]
      ring
  · obtain ⟨-, -, -, -, m⟩ := product_height D c
    exact (m fun y => c.cd (map_to_real_x α *ᵥ y) p).1 ((analytic_on_chart_iff c).2 (differentiableOn_pi.1 (tau_difference_formula c hc ce a) p)) _ (c.bij.2 y hy).1
  · obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 y hy
    obtain ⟨G, g1, g2⟩ := apply_group_element_at_index c hc ce hy
    rw [(shift_deriv c hc ce a m1 (G := G) (by rw [double_poly_map, e, g1])).fderiv, double_poly_map, q]
    exact Eq.trans (b := (G * (α.map (Rat.cast : ℚ → ℂ) * (D.pm y * c.B))).trace)
      (Finset.sum_congr rfl fun p _ => congrFun (mulVec_single_one _ p) p)
      ((trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc, g2]))

end almost_complex_lattice_automorphic.transfer_structure_congruence.Ab
