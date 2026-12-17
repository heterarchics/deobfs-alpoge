import Proofs.matrix_adjoint_invertibility

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform
open Matrix Complex Filter Topology NormedSpace
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms arc_relation_property)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership unit_product stability_inverse)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V p_adic_lift_bound E cocycle_multiplicativity)
open almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions (matrix_entry_analytic_analytic_matrix_valued_functions)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {ξ η Z Z' : vec_2 D.n ℂ} {G : sq_matrix D.n ℂ}

def left_right_mul (A B : sq_matrix D.n ℂ) : N.bracket_structure D.n →L[ℂ] N.bracket_structure D.n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => of.symm (A * of M * B)
      map_add' := fun M N => (congrArg (· * B) (mul_add A (of M) (of N))).trans (add_mul _ _ _)
      map_smul' := fun c M => (congrArg (· * B) (Matrix.mul_smul A c (of M))).trans (Matrix.smul_mul _ _ _) }
theorem matrix_mul_assoc_special (A B M : sq_matrix D.n ℂ) : left_right_mul A B M = (A * M * B : sq_matrix D.n ℂ) := rfl
section
open scoped Matrix.Norms.Operator
theorem exp_matrix_has_deriv_at_zero (A : sq_matrix D.n ℂ) : HasDerivAt (F := N.bracket_structure D.n) (fun t : ℂ => (exp (t • A) : sq_matrix D.n ℂ)) A 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have := (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const A (0 : ℂ))
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
end
open scoped Matrix.Norms.Elementwise
theorem base_structure_exists (Z : vec_2 D.n ℂ) : ∃ γ : ℂ → sq_matrix D.n ℂ, γ 0 = 1 ∧ (∀ t, is_good_transform D (γ t)) ∧
    HasDerivAt (F := N.bracket_structure D.n) γ (ad D.L ℂ Z) 0 :=
  ⟨fun t => exp (t • ad D.L ℂ Z), by simp only [zero_smul, NormedSpace.exp_zero], fun t => by
    simp only [← L.ad_smul_linear_bilinear_symplectic_bounds]
    exact ⟨isUnit_det_of_right_inverse (L.exp_delta_mul_exp_neg_delta _), L.exp_conjugation_formula _⟩, exp_matrix_has_deriv_at_zero _⟩
theorem determinant_of_identity_is_zero : D.co x x = 0 := by
  rw [data_bundle_almost_complex_lattice_automorphic.co, show D.pm x *ᵥ unit_conjugate x = 0 from N.matrix_regularity_and_sqrt.neg_sqrt_vec_ker (N.matrix_regularity_and_sqrt.ad_self_zero _), mulVec_zero, smul_zero]
theorem e2_at_zero_is_one : D.e2 0 = 1 := by rw [data_bundle_almost_complex_lattice_automorphic.e2, L.ad_zero_simultaneous_diagonalization_lie]; simp
theorem eval_shift_identity_matrix_flow_and_coordinate_transform (G : sq_matrix D.n ℂ) (x : vec_2 D.n ℝ) : D.twisted_determinant G x = D.twisted_determinant (G * E D x) D.y₀ := by
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, determinant_of_identity_is_zero, e2_at_zero_is_one, mul_one, mul_assoc _ G]
theorem analytic_at_eval_composite {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {A : F → sq_matrix D.n ℂ} {p : F} (h : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt p) A)
    (x : vec_2 D.n ℝ) : AnalyticAt ℂ (fun q => D.twisted_determinant (A q) x) p :=
  matrix_entry_analytic_analytic_matrix_valued_functions.det (𝕜 := ℂ) (((((matrix_entrywise_polynomial_growth_bound.const _).mul h).mul (matrix_entrywise_polynomial_growth_bound.const _)).mul (matrix_entrywise_polynomial_growth_bound.const _)).add (matrix_entrywise_polynomial_growth_bound.const _))

variable (ch : arc_relation_property) (property_N : structural_axioms)
include ch property_N
theorem deriv_of_eval_along_curve {γ : ℂ → sq_matrix D.n ℂ} (h0 : γ 0 = 1) (h : HasDerivAt (F := N.bracket_structure D.n) γ (ad D.L ℂ Z) 0) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.twisted_determinant (γ t) x) (la D Z (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := det_derivative_at_zero (n := D.n)
  have := a.comp_hasDerivAt_of_eq 0 (((left_right_mul (D.filter_add_step D.y₀) (E D x * D.filter_add_step D.y₀)).hasFDerivAt.comp_hasDerivAt 0 h).add_const
    (1 - D.filter_add_step D.y₀ : sq_matrix D.n ℂ)) (Eq.trans (by rw [h0, mul_one, ← mul_assoc, (p_adic_lift_bound ch property_N hx).2.2, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter zero_mem_V, add_sub_cancel])
      (congrArg (fun M : sq_matrix D.n ℂ => M + (1 - D.filter_add_step D.y₀)) (matrix_mul_assoc_special _ _ (γ 0)).symm))
  exact (this.congr_deriv ((congrArg A (matrix_mul_assoc_special _ _ _)).trans (b _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (fun M : sq_matrix D.n ℂ => det (M + (1 - D.filter_add_step D.y₀)))
      ((mul_assoc _ _ _).trans (matrix_mul_assoc_special _ _ _).symm))
theorem ad_trace_zero (hx : x ∈ D.X) (a : is_good_transform D G) : is_fixed_point_condition D G x y ↔ is_fixed_point_condition D (G * E D x) D.y₀ y :=
  (((property_N D).2.2 _ zero_mem_V).2.2.2 _ _ (p_adic_lift_bound ch property_N hx).1 (p_adic_lift_bound ch property_N hx).2.1).2.1 _ _ a

variable (galois_span : N.spectral_data_statement)
include galois_span
theorem small_truncation_span (a : is_good_transform D G) (t : is_fixed_point_condition D G D.y₀ y) : ∃ Ψ : N.bracket_structure D.n → vec_2 D.n ℂ, AnalyticAt ℂ Ψ G ∧
    (∀ Z, fderiv ℂ Ψ G (ad D.L ℂ Z * G : sq_matrix D.n ℂ) = V D Z (D.co D.y₀ y)) ∧
    ∀ O ∈ 𝓝[D.X] y, ∀ᶠ M in 𝓝 G, is_good_transform D M → ∃ y' ∈ O, is_fixed_point_condition D M D.y₀ y' ∧ D.co D.y₀ y' = Ψ M := by
  obtain ⟨Φ, phi_is_analytic, b, h⟩ := galois_span D _ zero_mem_V _ zero_mem_V
  obtain ⟨_, -, -, h'⟩ := galois_span D _ zero_mem_V _ t.1
  have hy := t.1
  have i := exponential_inverse_identity ch hy
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := p_adic_lift_bound ch property_N hy
  have abs_le_one_cases := stability_inverse c1 i'
  have u := mul_nonsing_inv _ a.1
  have e : left_right_mul (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) G = (1 : sq_matrix D.n ℂ) := by
    rw [matrix_mul_assoc_special, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, i]
  have m := fun x hx G y a t => (((property_N D).2.2 x hx).2.2.2 G y a t).2.1
  refine ⟨fun M => D.co D.y₀ y + Φ (left_right_mul (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) M),
    analyticAt_const.add (phi_is_analytic.comp_of_eq (ContinuousLinearMap.analyticAt _ _) e), fun Z => ?_, fun O hO => ?_⟩
  · have hf := (congrArg (HasFDerivAt Φ (fderiv ℂ Φ (1 : sq_matrix D.n ℂ))) e).mpr phi_is_analytic.differentiableAt.hasFDerivAt
    refine (DFunLike.congr_fun ((hf.comp _ (left_right_mul _ _).hasFDerivAt).const_add _).fderiv _).trans
      ((congrArg (fderiv ℂ Φ (1 : sq_matrix D.n ℂ)) (?_ : D.e2 _ * (_ * G) * (G⁻¹ * E D y) = ad D.L ℂ _)).trans (b _ rfl))
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, abs_le_one_cases.2, mul_assoc, i, mul_one]
  have t1 : Tendsto (fun M : sq_matrix D.n ℂ => D.e2 (-D.co D.y₀ y) * M * (G⁻¹ * E D y)) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' ((continuous_const.mul continuous_id).mul continuous_const) _ _ ((matrix_mul_assoc_special _ _ _).symm.trans e)
  have t2 : Tendsto (fun M : sq_matrix D.n ℂ => M * G⁻¹) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' (continuous_id.mul continuous_const) _ _ u
  filter_upwards [t1.eventually (h _ univ_mem), t2.eventually (h' O hO)] with M q_bracket_bound pm_identity matrix_M_is_positive
  have a1 := unit_product (unit_product abs_le_one_cases matrix_M_is_positive) (unit_product (stability_inverse a u) c1)
  have a2 := unit_product matrix_M_is_positive (stability_inverse a u)
  obtain ⟨z, -, one_le_y_x, y2⟩ := q_bracket_bound a1
  obtain ⟨y', o, t', -⟩ := pm_identity a2
  refine ⟨y', o, nonsing_inv_mul_cancel_right _ M a.1 ▸ (m _ zero_mem_V _ _ a t _ _ a2).1 t',
    (coordinate_eq_eta ch ((ad_trace_zero ch property_N one_le_y_x.1 c1).1 ((m _ zero_mem_V _ _ a1 one_le_y_x _ _ c1).2 ?_)) ?_ ?_).trans
      (congrArg (_ + ·) (y2.trans (congrArg Φ (matrix_mul_assoc_special _ _ _).symm)))⟩
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, i', one_mul]
    exact (ad_trace_zero ch property_N hy a2).1 t'
  · rw [← mulVec_mulVec, e2_action_on_y0 (distance_bound_for_approximants_probabilistic_independence_bounds ch one_le_y_x.1), mulVec_add, mulVec_smul, e2_action_on_y0 (distance_bound_for_approximants_probabilistic_independence_bounds ch hy), e2_fixes_invariant_vector (distance_bound_for_approximants_probabilistic_independence_bounds ch hy) (distance_bound_for_approximants_probabilistic_independence_bounds ch one_le_y_x.1),
      smul_add, add_assoc]
  · rw [mulVec_add, distance_bound_for_approximants_probabilistic_independence_bounds ch hy, distance_bound_for_approximants_probabilistic_independence_bounds ch one_le_y_x.1]
theorem aeval_is_ad_invariant {γ : ℂ → sq_matrix D.n ℂ} (g_at_base : γ 0 = 1) (ga : ∀ s, is_good_transform D (γ s)) (h_mu_property : HasDerivAt (F := N.bracket_structure D.n) γ (ad D.L ℂ Z) 0)
    (hx : x ∈ D.X) : ∃ c : ℂ → vec_2 D.n ℂ, D.co D.y₀ x = c 0 ∧ HasDerivAt c (V D Z (D.co D.y₀ x)) 0 ∧
      ∀ O ∈ 𝓝[D.X] x, ∀ᶠ s in 𝓝 0, ∃ x' ∈ O, is_fixed_point_condition D (γ s) x x' ∧ D.co D.y₀ x' = c s := by
  obtain ⟨c1, c2, -⟩ := p_adic_lift_bound ch property_N hx
  obtain ⟨Φ, p1, p2, two_pow_le_ack_three⟩ := small_truncation_span ch property_N galois_span c1 c2
  have d1 := (left_right_mul 1 (E D x)).hasFDerivAt.comp_hasDerivAt 0 h_mu_property
  have e1 : E D x = 1 * γ 0 * E D x := by rw [g_at_base, one_mul, one_mul]
  have t1 : Tendsto (fun s => 1 * γ s * E D x) (𝓝 0) (𝓝 (E D x)) :=
    d1.continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 e1.symm))
  refine ⟨fun s => Φ (1 * γ s * E D x : sq_matrix D.n ℂ), ?_, (p1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 e1).congr_deriv
    ((congrArg (fderiv ℂ Φ (E D x)) (congrArg (· * E D x) (one_mul (ad D.L ℂ Z)))).trans (p2 Z)),
    fun O hO => (t1.eventually (two_pow_le_ack_three O hO)).mono fun s r => ?_⟩
  · obtain ⟨y', -, r1, r2⟩ := (two_pow_le_ack_three _ univ_mem).self_of_nhds c1
    exact ((((property_N D).2.2 _ zero_mem_V).2.2.2 _ _ c1 c2).1 _ r1 ▸ r2).trans (congrArg Φ e1)
  · obtain ⟨x', o, r1, r2⟩ := r (unit_product (unit_product N.matrix_regularity_and_sqrt.one_is_in_domain (ga s)) c1)
    rw [one_mul] at r1
    exact ⟨x', o, (ad_trace_zero ch property_N hx (ga s)).2 r1, r2⟩
theorem multiplicative_action_instance (hx : x ∈ D.X) (a : is_good_transform D G) (t : is_fixed_point_condition D G x y) : ∃ ψ : vec_2 D.n ℂ → vec_2 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
    (∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, is_fixed_point_condition D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x')) ∧ ∀ Z,
      fderiv ℂ ψ (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) = V D (G *ᵥ Z) (D.co D.y₀ y) ∧
      fderiv ℂ (fun ξ => D.twisted_determinant (G * D.e2 ξ) D.y₀) (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) =
        (la D (G *ᵥ Z) (D.co D.y₀ y) - la D Z (D.co D.y₀ x)) * D.twisted_determinant G x := by
  obtain ⟨Ψ, q_bracket_bound, -, ev_negation_identity⟩ := small_truncation_span ch property_N galois_span (unit_product a (p_adic_lift_bound ch property_N hx).1) ((ad_trace_zero ch property_N hx a).1 t)
  have perm_cond_apply : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt (D.co D.y₀ x)) fun ξ => G * D.e2 ξ := (matrix_entrywise_polynomial_growth_bound.const _).mul (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 analyticAt_id))
  obtain ⟨ψ, analytic, mv⟩ : ∃ ψ : vec_2 D.n ℂ → vec_2 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
      ∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, is_fixed_point_condition D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x') := by
    refine ⟨_, q_bracket_bound.comp_of_eq perm_cond_apply.analytic rfl, fun O hO => ?_⟩
    filter_upwards [(perm_cond_apply.analytic.continuousAt.tendsto.comp (coordinate_map_continuous_matrix_flow_and_coordinate_transform ch hx)).eventually (ev_negation_identity O hO), self_mem_nhdsWithin] with x' q h
    exact (q (unit_product a (p_adic_lift_bound ch property_N h).1)).imp fun y' r => ⟨r.1, (ad_trace_zero ch property_N h a).2 r.2.1, r.2.2⟩
  refine ⟨ψ, analytic, mv, fun Z => ?_⟩
  obtain ⟨γ, g_at_base, ga, h_mu_property⟩ := base_structure_exists Z
  have u := mul_nonsing_inv _ a.1
  have h_g_exists_2 : G * γ 0 * G⁻¹ = 1 := by rw [g_at_base, mul_one, u]
  have a_i_in_sphere_radius_one := fun s => unit_product (unit_product a (ga s)) (stability_inverse a u)
  have derivation_valuation_product_estimate : HasDerivAt (F := N.bracket_structure D.n) (fun s => (G * γ s * G⁻¹ : sq_matrix D.n ℂ)) (ad D.L ℂ (G *ᵥ Z)) 0 :=
    ((left_right_mul G G⁻¹).hasFDerivAt.comp_hasDerivAt 0 h_mu_property).congr_deriv
      (show G * ad D.L ℂ Z * G⁻¹ = _ by rw [a.2, mul_nonsing_inv_cancel_right _ _ a.1])
  obtain ⟨c, c0, cd, ce⟩ := aeval_is_ad_invariant ch property_N galois_span g_at_base ga h_mu_property hx
  obtain ⟨c', -, h_cont_diff_4, h_embedding_prop_3⟩ := aeval_is_ad_invariant ch property_N galois_span (γ := fun s => G * γ s * G⁻¹) h_g_exists_2 a_i_in_sphere_radius_one derivation_valuation_product_estimate t.1
  have m := ((property_N D).2.2 _ hx).2.2.2
  have ev : ∀ᶠ s in 𝓝 0, ψ (c s) = c' s ∧
      D.twisted_determinant (G * D.e2 (c s)) D.y₀ * D.twisted_determinant (γ s) x = D.twisted_determinant (G * γ s * G⁻¹) y * D.twisted_determinant G x := by
    filter_upwards [ce _ (mv _ univ_mem), h_embedding_prop_3 _ univ_mem] with s ⟨x', ⟨y', _, s1, s2⟩, cancellation_mod_three, existence_bound_nat_param⟩ ⟨y'', _, iterated_ack_right_bound, e6_weight_finset⟩
    have e7_weight_finset := ((m _ _ a t).2.1 _ _ (a_i_in_sphere_radius_one s)).1 iterated_ack_right_bound
    rw [nonsing_inv_mul_cancel_right _ _ a.1] at e7_weight_finset
    rw [← existence_bound_nat_param, ← s2, ← e6_weight_finset, ← eval_shift_identity_matrix_flow_and_coordinate_transform, ← cocycle_multiplicativity ch property_N hx (ga s) cancellation_mod_three, ← cocycle_multiplicativity ch property_N hx a t, nonsing_inv_mul_cancel_right _ _ a.1,
      (m _ _ (unit_product a (ga s)) e7_weight_finset).1 y' (((m _ _ (ga s) cancellation_mod_three).2.1 _ _ a).1 s1)]
    exact ⟨rfl, rfl⟩
  refine ⟨(analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).unique
    (h_cont_diff_4.congr_of_eventuallyEq (ev.mono fun _ h => h.1)), ?_⟩
  have := ((((analytic_at_eval_composite perm_cond_apply D.y₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).fun_mul
    (deriv_of_eval_along_curve ch property_N g_at_base h_mu_property hx)).unique (((deriv_of_eval_along_curve ch property_N (γ := fun s => G * γ s * G⁻¹) h_g_exists_2 derivation_valuation_product_estimate t.1).mul_const
      (D.twisted_determinant G x)).congr_of_eventuallyEq (ev.mono fun _ h => h.2)))
  simp only [Function.comp_apply, ← c0, ← eval_shift_identity_matrix_flow_and_coordinate_transform] at this
  rw [g_at_base, unit_element_one ch property_N hx] at this
  linear_combination this

end almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform
