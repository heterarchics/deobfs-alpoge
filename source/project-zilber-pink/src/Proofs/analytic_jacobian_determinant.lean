import Proofs.galois_span_factorization
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open Matrix Complex Filter Topology automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.group_action_analytic_solution almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions almost_complex_lattice_automorphic.group_action_analytic_solution.bilinear_symplectic_bounds almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership)
variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {t : sq_matrix D.n ℝ} (g : uniformly_expressible_family D t) {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include g h

theorem analytic_at_composed_map_local_invertibility_and_analytic_estimates : AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v := by
  have property_N := L.eventual_algebraicity_holds
  obtain ⟨F, -, hF⟩ := left c
  have approx_of_leq_R : ∀ u, is_good_transform D (D.e2 (c.B *ᵥ u)) := fun u => (property_N D).1 _ (((property_N D).2.2 _ y0_in_X_adjoint_action_invariant_subspace).2.1 _ (pm_fixes_neg_I_eigenvector (mulvec_KB_eq_neg_I_smul c u)))
  have ga : ∀ u, is_good_transform D (t.map ofReal * D.e2 (c.B *ᵥ u)) := fun u => N.matrix_regularity_and_sqrt.unit_product (map_ofReal_preserves g.1) (approx_of_leq_R u)
  have tg : ∀ u ∈ c.Ω, is_fixed_point_condition D (t.map ofReal * D.e2 (c.B *ᵥ u)) D.y₀ (t *ᵥ c.pt u) := fun u hu => by
    have tr := (((L.arc_relation_property_instance D).1 _ y0_in_X_adjoint_action_invariant_subspace).2 _ (c.bij.1 u hu).1).2.1
    rw [co_composition_eq_B_mul c hu] at tr
    exact (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.hom_composition_action property_N y0_in_X_adjoint_action_invariant_subspace (approx_of_leq_R u) tr (map_ofReal_preserves g.1)).1 (map_ofReal_preserves_action g (c.bij.1 u hu).1)
  have analytic : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt v) fun u => t.map ofReal * D.e2 (c.B *ᵥ u) := (matrix_entrywise_polynomial_growth_bound.const _).mul (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 (linear_combination_of_evaluations c.B.mulVecLin v)))
  refine ((linear_combination_of_evaluations F _).comp (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.co_exp_ad_eq_xi property_N galois_span y0_in_X_adjoint_action_invariant_subspace analytic ga (tg v h)).2.2).congr ((c.op.1.eventually_mem h).mono fun u hu => ?_)
  show F (D.co D.y₀ (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.inverse_branch_def D.y₀ (t.map ofReal * D.e2 (c.B *ᵥ u)))) = c.cd (t *ᵥ c.pt u)
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.trace_via_single_entries property_N y0_in_X_adjoint_action_invariant_subspace (ga u) (tg u hu)]
  exact hF _ (g.2 _ (c.bij.1 u hu).1)

theorem jacobian_determinant_equals_one : D.twisted_determinant (t.map ofReal) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap).det = 1 := by
  have hc := L.lie_algebra_property_instance
  have ce := L.lie_instance
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 _ (g.2 _ (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (t *ᵥ c.pt v)) v
    (c.analytic.1 _ m1).differentiableAt.hasFDerivAt
    ((analytic_at_composed_map_local_invertibility_and_analytic_estimates c g h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap t.mulVecLin).hasFDerivAt.comp v
        (c.analytic.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (g.2 _ (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (t *ᵥ c.pt v)) (A *ᵥ w) = t *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have g_inverse_lipschitz : ∀ η w, D.embed_right_real D.y₀ *ᵥ η = I • η →
      fixed_subfield_def D (t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = fixed_subfield_def D η (c.B *ᵥ w) := fun η w e => by
    have f := param_matrix c hc ce h e
    have p := pair_height_add c hc ce m1 (u := t.map ofReal *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [double_poly_map, data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.mat_vec_mul_commutes_real_embedding, mulVec_mulVec, ← (map_ofReal_preserves g.1).2, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w_is_grade_zero (E := (D.embed_right_real D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) neg_I_squared
      (uniform_ball D.mem) (shift (mulvec_KB_eq_neg_I_smul c v)) (mulvec_KB_eq_neg_I_smul c w)
    have z' : ∀ x, fixed_subfield_def D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← bilinear_form_ad_antisymmetry, z, map_zero]
    rw [e2, L.mat_vec_mul_commutes_real_embedding, bilinear_form_matrix_repr, N.matrix_regularity_and_sqrt.unit_conjugates_form (map_ofReal_preserves g.1), ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((pair_height_add c hc ce h f w).symm.trans p)]
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := matrix_image c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.filter_add_step D.y₀ * t.map ofReal * D.e2 (c.B *ᵥ v) * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀))ᵀ * transpose_relation D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = transpose_relation D.L ℂ := matrix_bilinear_form_injective fun u x => by
    have b : ∀ s w, fixed_subfield_def D (D.filter_add_step D.y₀ *ᵥ s) (c.B *ᵥ w) = fixed_subfield_def D s (c.B *ᵥ w) := fun s w => by
      rw [← bilinear_form_pm_conjugate, pm_fixes_neg_I_eigenvector (mulvec_KB_eq_neg_I_smul c w)]
    have a := g_inverse_lipschitz _ (G *ᵥ x) (J_eigenvalue D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← bilinear_form_matrix_repr, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = fixed_subfield_def D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, bilinear_form_pm_conjugate, fixes_I_eigenvector (J_eigenvalue D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, co_composition_eq_B_mul c h]
  exact mul_right_cancel₀ (M_nonsingular D.mem) (this.trans (one_mul _).symm)

omit g h in
theorem analytic_det_one_holds : analytic_det_one := fun _ c _ g _ h => ⟨analytic_at_composed_map_local_invertibility_and_analytic_estimates c g h, by
  rw [mul_comm, ← jacobian_determinant_equals_one c g h, LinearMap.det_toMatrix']⟩

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
