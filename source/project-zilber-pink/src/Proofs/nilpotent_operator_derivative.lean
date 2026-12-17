import Proofs.galois_span_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem product_upper_set (a b c : ℂ) : HasDerivAt (fun ζ : ℂ => a + ζ * b + ζ * ζ * c) b 0 :=
  ((((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' (0 : ℂ))).mul_const c)).congr_deriv (by simp)
theorem scaled_matrix_hasDerivAt (Z : vec_2 D.n ℂ) : HasDerivAt (fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j) (fun i j => ad D.L ℂ Z i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have : (fun ζ : ℂ => D.e2 (ζ • Z) i j) =
        fun ζ => (1 : sq_matrix D.n ℂ) i j + ζ * ad D.L ℂ Z i j + ζ * ζ * (2⁻¹ * (ad D.L ℂ Z ^ 2) i j) := funext fun ζ => by
      rw [data_bundle_almost_complex_lattice_automorphic.e2, L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    show HasDerivAt (fun ζ : ℂ => D.e2 (ζ • Z) i j) (ad D.L ℂ Z i j) 0
    rw [this]
    exact product_upper_set _ _ _
theorem seminorm_growth_bound {C t : ℝ} (tuple_x : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C) {Z : vec_2 D.n ℂ} (h3 : ad D.L ℂ Z ^ 3 = 0) (t0 : 0 < t)
    (h : ∀ ζ ∈ ball (0 : ℂ) t, ∃ p, is_fixed_point_condition D (D.e2 (ζ • Z)) D.y₀ p) : ‖D.pm D.y₀ *ᵥ Z‖ ≤ C / t := by
  have property_N := eventual_algebraicity_holds
  have ga : ∀ ζ : ℂ, is_good_transform D (D.e2 (ζ • Z)) := fun ζ => (property_N D).1 _ (by rw [L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, h3, smul_zero])
  have analytic : ∀ p : ℂ, matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt p) fun ζ : ℂ => D.e2 (ζ • Z) := fun p => is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 (analyticAt_id.smul analyticAt_const))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → vec_2 D.n ℂ, φ = fun ζ => D.co D.y₀ (inverse_branch_def D.y₀ (D.e2 (ζ • Z))) := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ φ (ball 0 t) := fun ζ hζ => by
    rw [hφ]; exact (co_exp_ad_eq_xi property_N galois_span zero_mem_V (analytic ζ) ga (inverse_branch_satisfies_equation (h ζ hζ))).2.2.differentiableAt.differentiableWithinAt
  have germ_at_zero : D.e2 ((0 : ℂ) • Z) = 1 := by rw [zero_smul, e2_at_zero_is_one]
  have phi_is_nonzero : φ 0 = 0 := by rw [congrFun hφ 0, germ_at_zero, trace_via_single_entries property_N zero_mem_V one_is_in_domain (unit_one_diagonal zero_mem_V), determinant_of_identity_is_zero]
  have b := norm_deriv_le_div_of_mapsTo_ball d (R₂ := C) (fun ζ hζ => by
    rw [phi_is_nonzero, mem_closedBall_zero_iff, congrFun hφ ζ]; exact tuple_x _ (inverse_branch_satisfies_equation (h ζ hζ)).1) t0
  obtain ⟨Φ, phi_is_analytic, fderiv_phi_at_identity, k⟩ := galois_span D _ zero_mem_V _ zero_mem_V
  have h_main_conjunction : (fun i j => D.e2 ((0 : ℂ) • Z) i j) = (1 : sq_matrix D.n ℂ) := germ_at_zero
  have matrix_entry_bound_conjTranspose := (scaled_matrix_hasDerivAt Z).continuousAt.tendsto
  rw [h_main_conjunction] at matrix_entry_bound_conjTranspose
  have ev : φ =ᶠ[𝓝 0] Φ ∘ fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j := (matrix_entry_bound_conjTranspose.eventually (k _ univ_mem)).mono fun ζ hζ => by
    obtain ⟨y, -, k_leq_R_bound, card_le_two_pow_T⟩ := hζ (ga ζ)
    rw [congrFun hφ ζ, trace_via_single_entries property_N zero_mem_V (ga ζ) k_leq_R_bound]
    exact card_le_two_pow_T
  rw [ev.deriv_eq, (phi_is_analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (scaled_matrix_hasDerivAt Z) h_main_conjunction.symm).deriv] at b
  exact (congrArg norm (fderiv_phi_at_identity Z rfl)).symm.trans_le b

end almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
