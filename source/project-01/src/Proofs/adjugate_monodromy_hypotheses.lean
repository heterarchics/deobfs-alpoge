import Mathlib
import Proofs.analytic_ode_continuation
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma adjugate_matrix_identity {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have h_analytic_at_2 : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have h_decomp_14 : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [h_analytic_at_2, h_decomp_14, smul_sub]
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

private lemma group_element_times_inverse_equals_one {g : ℕ} (γ : multiplicative_submultiplicative g) : gamma_matrix_over_ring ℂ γ * gamma_matrix_over_ring ℂ γ⁻¹ = 1 := by
  have h1 : (γ : real_matrix g ℤ) * ((γ⁻¹ : multiplicative_submultiplicative g) : real_matrix g ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  simp only [gamma_matrix_over_ring]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem monodromy_hypotheses_hold : hypotheses_for_monodromy := by
  unfold hypotheses_for_monodromy analytic_diophantine_approximation inner_derivation_mod
  intro extension_defect lattice_domain_bound g m d _ _ U v1 C h S Γ 𝔥 s block_map kronecker_delta_index hcov hpre hΓ sym_implies hs hgm h0 aeval_homogeneous_scaling_independence_valuation γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : real_matrix g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (conjugate_by_gamma_group_action_analytic_solution ℂ γ b - b) = 0
  let bounded_poly_property : product_formula_admissible g d (dimension_type g × dimension_type g) → real_matrix g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let matrix_weighted_bound_property : product_formula_admissible g d (dimension_type g × dimension_type g) → real_matrix g ℂ := fun p =>
    bounded_poly_property p * (C.tower_fixed_subgroup p.2.1).adjugate * b * C.tower_fixed_subgroup p.2.1 * (bounded_poly_property p).adjugate -
      ((bounded_poly_property p).det * (C.tower_fixed_subgroup p.2.1).det) • b
  let F : product_formula_admissible g d (dimension_type g × dimension_type g) → ℂ := fun p => ℓ (matrix_weighted_bound_property p)
  have h_analytic_nearby : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, det_bound_divisibility⟩ := extension_defect ℂ (product_formula_admissible g d (dimension_type g × dimension_type g)) {p}
    have hE : matrix_analytic_on ℂ bounded_poly_property {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : dimension_type g × dimension_type g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : matrix_analytic_on ℂ (fun q : product_formula_admissible g d (dimension_type g × dimension_type g) => C.tower_fixed_subgroup q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : product_formula_admissible g d (dimension_type g × dimension_type g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (upper_triangle_function g) (dimension_type g × dimension_type g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (approximation_structure_probabilistic_independence_bounds g (dimension_type g × dimension_type g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : product_formula_admissible g d (dimension_type g × dimension_type g) => r.2.1)
        (C.matrix_analytic i j q.2.1 (sym_implies q hp)) hpr
    have hbc : matrix_analytic_on ℂ (fun _ : product_formula_admissible g d (dimension_type g × dimension_type g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨det_ne_zero_7, h_det_bound_6, -⟩ := det_bound_divisibility _ bounded_poly_property hE
    obtain ⟨h_det_bound_4, h_divisibility_11, -⟩ := det_bound_divisibility _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE h_divisibility_11).1 hbc).1
      hG).1 h_det_bound_6).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => matrix_weighted_bound_property q i j) p := fun i j => by
      simp only [matrix_weighted_bound_property, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((det_ne_zero_7 p rfl).mul (h_det_bound_4 p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, matrix_weighted_bound_property q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => linear_map_matrix_expansion_symmetric_matrix_foundation_2 ℓ (matrix_weighted_bound_property q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g (dimension_type g × dimension_type g) := fun w => (s w, fun e => block_map w e.1 e.2)
  have hσ : ContinuousAt σ kronecker_delta_index :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 kronecker_delta_index rfl).continuousAt)
  have root_sys_eq_matrix : ∀ w, bounded_poly_property (w, σ w) = block_map w := fun w => by ext i j; rfl
  have cone_witt_cond : ∀ᶠ w in 𝓝 kronecker_delta_index, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [aeval_homogeneous_scaling_independence_valuation] with w ⟨w_in_s, hz_2, hc⟩
    refine ⟨w_in_s, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) hz_2
    have hc_left := hc.1
    have hX : (block_map w).det ≠ 0 := by
      rw [Matrix.det_mul] at hc_left
      exact left_ne_zero_of_mul hc_left
    have h_det_is_unit_2 : IsUnit (C.tower_fixed_subgroup (s w)).det := isUnit_iff_ne_zero.mpr hY
    have h_det_unit_2 : IsUnit (block_map w).det := isUnit_iff_ne_zero.mpr hX
    have h_inv_decomposition : (C.G (s w))⁻¹ = C.μ (s w) • (C.tower_fixed_subgroup (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [analytic_connection_data.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ h_det_is_unit_2])
    have hconj : block_map w * (C.G (s w))⁻¹ * b * (block_map w * (C.G (s w))⁻¹)⁻¹ =
        block_map w * (C.tower_fixed_subgroup (s w))⁻¹ * b * (C.tower_fixed_subgroup (s w) * (block_map w)⁻¹) := by
      rw [h_inv_decomposition, Matrix.mul_smul]
      refine scalar_mul_conjugation_simplification _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ h_det_is_unit_2, Matrix.mul_nonsing_inv _ h_det_unit_2]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, matrix_weighted_bound_property, root_sys_eq_matrix]
    rw [adjugate_matrix_identity _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have house_zero_eq_zero_house_function_and_theta_polynomials := lattice_domain_bound g d (dimension_type g × dimension_type g) h S Γ hcov hpre F h_analytic_nearby ⟨kronecker_delta_index, σ, hσ, cone_witt_cond⟩
  obtain ⟨hp0, h_w_nonneg, hc0⟩ := aeval_homogeneous_scaling_independence_valuation.self_of_nhds
  have h_lt_self : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.E_element_sum_zero γ⁻¹ h_lt_self (kronecker_delta_index, σ kronecker_delta_index) hp0
  have chosen_property := house_zero_eq_zero_house_function_and_theta_polynomials _ hq
  obtain ⟨κ, hκ, h_aeval_ne_zero⟩ := C.r_equivariance_under_sl2z γ⁻¹ (hΓ h_lt_self) (s kronecker_delta_index) (sym_implies _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s kronecker_delta_index) h_w_nonneg
  set A := C.tower_fixed_subgroup (s kronecker_delta_index) with ha_def_2
  have lex_value_group : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : gamma_matrix_over_ring ℂ γ⁻¹ * gamma_matrix_over_ring ℂ γ = 1 := by
    simpa using group_element_times_inverse_equals_one γ⁻¹
  have hX : (block_map kronecker_delta_index).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have det_ne_zero_3 : (gamma_matrix_over_ring ℂ γ⁻¹).det ≠ 0 := by
    intro k_nonneg_2
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, k_nonneg_2, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (gamma_matrix_over_ring ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero det_ne_zero_3 hA)
  have hXe : block_map kronecker_delta_index = (C.μ (s kronecker_delta_index))⁻¹ • A := h0
  have inv_kronecker_eq : (block_map kronecker_delta_index)⁻¹ = C.μ (s kronecker_delta_index) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ lex_value_group])
  have h_inv_scaled : (κ • (gamma_matrix_over_ring ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * gamma_matrix_over_ring ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ lex_value_group, hPi])
  have hXY : block_map kronecker_delta_index * (κ • (gamma_matrix_over_ring ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s kronecker_delta_index))⁻¹ * κ⁻¹) • gamma_matrix_over_ring ℂ γ := by
    rw [h_inv_scaled, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ lex_value_group]
  have hYX : κ • (gamma_matrix_over_ring ℂ γ⁻¹ * A) * (block_map kronecker_delta_index)⁻¹ = (κ * C.μ (s kronecker_delta_index)) • gamma_matrix_over_ring ℂ γ⁻¹ := by
    rw [inv_kronecker_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ lex_value_group]
  simp only [F, matrix_weighted_bound_property, fiber_action_on_point] at chosen_property
  rw [show bounded_poly_property (kronecker_delta_index, extend_action γ⁻¹ (σ kronecker_delta_index).1, (σ kronecker_delta_index).2) = block_map kronecker_delta_index from by ext i j; rfl,
    show (σ kronecker_delta_index).1 = s kronecker_delta_index from rfl, h_aeval_ne_zero, adjugate_matrix_identity _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at chosen_property
  have hconj : ((C.μ (s kronecker_delta_index))⁻¹ * κ⁻¹) • gamma_matrix_over_ring ℂ γ * b * ((κ * C.μ (s kronecker_delta_index)) • gamma_matrix_over_ring ℂ γ⁻¹) =
      conjugate_by_gamma_group_action_analytic_solution ℂ γ b := by
    simp only [conjugate_by_gamma_group_action_analytic_solution, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s kronecker_delta_index) * ((C.μ (s kronecker_delta_index))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at chosen_property
  exact (mul_eq_zero.mp chosen_property).resolve_left (mul_ne_zero hX hY)

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
