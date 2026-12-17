import Proofs.group_action_analytic_solution
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

private lemma adjugate_matrix_identity {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have h_analytic_at : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have h_decomp_12 : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [h_analytic_at, h_decomp_12, smul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma scalar_mul_conjugation_simplification {n : Type} [Fintype n] [DecidableEq n] (k : ℂ) (hk : k ≠ 0)
    (P Q b : Matrix n n ℂ) (hPQ : P * Q = 1) :
    (k • P) * b * (k • P)⁻¹ = P * b * Q := by
  have hinv : (k • P)⁻¹ = k⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, hPQ])
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ hk, one_smul]

private lemma linear_map_matrix_expansion_symmetric_matrix_foundation_2 {n : Type} [Fintype n] [DecidableEq n]
    (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ) (M : Matrix n n ℂ) :
    ℓ M = ∑ i, ∑ j, M i j * ℓ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private lemma norm_mul_inverse_is_one {g : main_structure_unitary_approximation_setup} (γ : multiplicative_submultiplicative g) : coord_is_special ℂ γ * coord_is_special ℂ γ⁻¹ = 1 := by
  have h1 : g.ρ γ * g.ρ γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [coord_is_special]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem monodromy_hypotheses_hold : hypotheses_for_monodromy := by
  unfold hypotheses_for_monodromy analytic_diophantine_approximation inner_derivation_mod
  intro extension_defect lattice_domain_bound g m d _ _ U v1 C h S Γ 𝔥 s gl_int_to_matrix_R w_is_grade_zero hcov hpre hΓ sym_implies hs hgm h0 homogeneous_form_eval_diophantine_approximation_main_2 γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : matrix_over g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (conjugate_by_gamma_group_action_analytic_solution ℂ γ b - b) = 0
  let root_system_parameters : full_point g d (topologically_generates g × topologically_generates g) → matrix_over g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let algebraic_structure_data_centralizer_adjoin_approximation : full_point g d (topologically_generates g × topologically_generates g) → matrix_over g ℂ := fun p =>
    root_system_parameters p * (C.tower_fixed_subgroup p.2.1).adjugate * b * C.tower_fixed_subgroup p.2.1 * (root_system_parameters p).adjugate -
      ((root_system_parameters p).det * (C.tower_fixed_subgroup p.2.1).det) • b
  let F : full_point g d (topologically_generates g × topologically_generates g) → ℂ := fun p => ℓ (algebraic_structure_data_centralizer_adjoin_approximation p)
  have h_analytic_nearby : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, differentiability_of_matrix_determinant⟩ := extension_defect ℂ (full_point g d (topologically_generates g × topologically_generates g)) {p}
    have hE : matrix_analytic_on ℂ root_system_parameters {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : topologically_generates g × topologically_generates g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : matrix_analytic_on ℂ (fun q : full_point g d (topologically_generates g × topologically_generates g) => C.tower_fixed_subgroup q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : full_point g d (topologically_generates g × topologically_generates g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (upper_triangle_function g) (topologically_generates g × topologically_generates g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (approximation_structure_probabilistic_independence_bounds g (topologically_generates g × topologically_generates g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : full_point g d (topologically_generates g × topologically_generates g) => r.2.1)
        (C.matrix_analytic i j q.2.1 (sym_implies q hp)) hpr
    have hbc : matrix_analytic_on ℂ (fun _ : full_point g d (topologically_generates g × topologically_generates g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨det_ne_zero_5, h_det_bound_7, -⟩ := differentiability_of_matrix_determinant _ root_system_parameters hE
    obtain ⟨h_det_bound_5, h_divisibility_14, -⟩ := differentiability_of_matrix_determinant _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE h_divisibility_14).1 hbc).1
      hG).1 h_det_bound_7).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => algebraic_structure_data_centralizer_adjoin_approximation q i j) p := fun i j => by
      simp only [algebraic_structure_data_centralizer_adjoin_approximation, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((det_ne_zero_5 p rfl).mul (h_det_bound_5 p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, algebraic_structure_data_centralizer_adjoin_approximation q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => linear_map_matrix_expansion_symmetric_matrix_foundation_2 ℓ (algebraic_structure_data_centralizer_adjoin_approximation q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g (topologically_generates g × topologically_generates g) := fun w => (s w, fun e => gl_int_to_matrix_R w e.1 e.2)
  have hσ : ContinuousAt σ w_is_grade_zero :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 w_is_grade_zero rfl).continuousAt)
  have root_sys_eq_matrix : ∀ w, root_system_parameters (w, σ w) = gl_int_to_matrix_R w := fun w => by ext i j; rfl
  have cone_witt_cond : ∀ᶠ w in 𝓝 w_is_grade_zero, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with w ⟨w_in_s, hz_2, hc⟩
    refine ⟨w_in_s, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) hz_2
    have hc_left := hc.1
    have hX : (gl_int_to_matrix_R w).det ≠ 0 := by
      rw [Matrix.det_mul] at hc_left
      exact left_ne_zero_of_mul hc_left
    have h_det_is_unit_3 : IsUnit (C.tower_fixed_subgroup (s w)).det := isUnit_iff_ne_zero.mpr hY
    have h_det_unit : IsUnit (gl_int_to_matrix_R w).det := isUnit_iff_ne_zero.mpr hX
    have h_inv_decomposition : (C.G (s w))⁻¹ = C.μ (s w) • (C.tower_fixed_subgroup (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [analytic_connection_data.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ h_det_is_unit_3])
    have hconj : gl_int_to_matrix_R w * (C.G (s w))⁻¹ * b * (gl_int_to_matrix_R w * (C.G (s w))⁻¹)⁻¹ =
        gl_int_to_matrix_R w * (C.tower_fixed_subgroup (s w))⁻¹ * b * (C.tower_fixed_subgroup (s w) * (gl_int_to_matrix_R w)⁻¹) := by
      rw [h_inv_decomposition, Matrix.mul_smul]
      refine scalar_mul_conjugation_simplification _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ h_det_is_unit_3, Matrix.mul_nonsing_inv _ h_det_unit]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, algebraic_structure_data_centralizer_adjoin_approximation, root_sys_eq_matrix]
    rw [adjugate_matrix_identity _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have house_zero_eq_zero_house_function_and_theta_polynomials := lattice_domain_bound g d (topologically_generates g × topologically_generates g) h S Γ hcov hpre F h_analytic_nearby ⟨w_is_grade_zero, σ, hσ, cone_witt_cond⟩
  obtain ⟨hp0, h_w_nonneg, hc0⟩ := homogeneous_form_eval_diophantine_approximation_main_2.self_of_nhds
  have h_lt_self : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.u_range_countable γ⁻¹ h_lt_self (w_is_grade_zero, σ w_is_grade_zero) hp0
  have chosen_property := house_zero_eq_zero_house_function_and_theta_polynomials _ hq
  obtain ⟨κ, hκ, h_aeval_ne_zero⟩ := C.r_equivariance_under_sl2z γ⁻¹ (hΓ h_lt_self) (s w_is_grade_zero) (sym_implies _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s w_is_grade_zero) h_w_nonneg
  set A := C.tower_fixed_subgroup (s w_is_grade_zero) with ha_def_2
  have lex_value_group : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : coord_is_special ℂ γ⁻¹ * coord_is_special ℂ γ = 1 := by
    simpa using norm_mul_inverse_is_one γ⁻¹
  have hX : (gl_int_to_matrix_R w_is_grade_zero).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have det_ne_zero_2 : (coord_is_special ℂ γ⁻¹).det ≠ 0 := by
    intro k_nonneg
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, k_nonneg, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (coord_is_special ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero det_ne_zero_2 hA)
  have hXe : gl_int_to_matrix_R w_is_grade_zero = (C.μ (s w_is_grade_zero))⁻¹ • A := h0
  have inv_kronecker_eq : (gl_int_to_matrix_R w_is_grade_zero)⁻¹ = C.μ (s w_is_grade_zero) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ lex_value_group])
  have h_inv_scaled : (κ • (coord_is_special ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * coord_is_special ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ lex_value_group, hPi])
  have hXY : gl_int_to_matrix_R w_is_grade_zero * (κ • (coord_is_special ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s w_is_grade_zero))⁻¹ * κ⁻¹) • coord_is_special ℂ γ := by
    rw [h_inv_scaled, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ lex_value_group]
  have hYX : κ • (coord_is_special ℂ γ⁻¹ * A) * (gl_int_to_matrix_R w_is_grade_zero)⁻¹ = (κ * C.μ (s w_is_grade_zero)) • coord_is_special ℂ γ⁻¹ := by
    rw [inv_kronecker_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ lex_value_group]
  simp only [F, algebraic_structure_data_centralizer_adjoin_approximation, fiber_action_on_point] at chosen_property
  rw [show root_system_parameters (w_is_grade_zero, extend_action γ⁻¹ (σ w_is_grade_zero).1, (σ w_is_grade_zero).2) = gl_int_to_matrix_R w_is_grade_zero from by ext i j; rfl,
    show (σ w_is_grade_zero).1 = s w_is_grade_zero from rfl, h_aeval_ne_zero, adjugate_matrix_identity _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at chosen_property
  have hconj : ((C.μ (s w_is_grade_zero))⁻¹ * κ⁻¹) • coord_is_special ℂ γ * b * ((κ * C.μ (s w_is_grade_zero)) • coord_is_special ℂ γ⁻¹) =
      conjugate_by_gamma_group_action_analytic_solution ℂ γ b := by
    simp only [conjugate_by_gamma_group_action_analytic_solution, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s w_is_grade_zero) * ((C.μ (s w_is_grade_zero))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at chosen_property
  exact (mul_eq_zero.mp chosen_property).resolve_left (mul_ne_zero hX hY)

end almost_complex_lattice_automorphic.group_action_analytic_solution
