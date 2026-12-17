import Proofs.symplectic_bilinear_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution.cayley_transform_and_chart_properties
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure almost_complex_lattice_automorphic.group_action_analytic_solution.boundary_growth_and_weight_bounds almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions almost_complex_lattice_automorphic.group_action_analytic_solution.bilinear_symplectic_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

variable {n : ℕ} {L : structure_alt_jac n}

lemma cayley_transform_identity_cayley_transform_and_chart_properties {y : vec_2 n ℝ} (h : y ∈ special_mu_set L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y = -ad L ℝ y := by
  rw [add_mul, one_mul, Matrix.smul_mul, ← pow_succ, h.1]
  module
lemma cayley_transform_involution {y : vec_2 n ℝ} (h : y ∈ special_mu_set L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = 1 := by
  have e : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y ^ 2 = -ad L ℝ y ^ 2 :=
    (congrArg _ (pow_two _)).trans (by rw [← mul_assoc, cayley_transform_identity_cayley_transform_and_chart_properties h, neg_mul, pow_two])
  rw [mul_add, mul_one, Matrix.mul_smul, e, smul_neg, add_neg_cancel_right]

lemma product_upper_set (L : structure_alt_jac n) (P Q : sq_matrix n ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (y : vec_2 n ℝ) (i j : Fin n),
    |(P * (1 + (2 : ℝ) • ad L ℝ y ^ 2) * Q : sq_matrix n ℝ) i j| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, C0, h⟩ := bilinear_deriv_lift (W := Fin n → Fin n → ℝ) (((LinearMap.mul ℝ (sq_matrix n ℝ)).compl₁₂
    (LinearMap.mulLeft ℝ P ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℝ) (LinearMap.mulRight ℝ Q ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℝ)).compr₂ (ofLinearEquiv ℝ).symm.toLinearMap)
  have en : ∀ (M : sq_matrix n ℝ) i j, |M i j| ≤ ‖of.symm M‖ := fun M i j =>
    (norm_le_pi_norm (of.symm M i) j).trans (norm_le_pi_norm (of.symm M) i)
  refine ⟨‖of.symm (P * Q)‖ + 2 * C, by positivity, fun y i j => ?_⟩
  have a := (en (P * ad L ℝ y * (ad L ℝ y * Q)) i j).trans (h y y)
  have b := en (P * Q) i j
  rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, pow_two, ← mul_assoc, mul_assoc _ _ Q,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  nlinarith [mul_nonneg (norm_nonneg (of.symm (P * Q))) (sq_nonneg ‖y‖)]

theorem specialized_chart_implication (u1 : beta_representation_prop) : implication_to_specialized_chart := by
  intro scalar_form_under_central_commutation D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ to_transfer_data
  have a_E_j_commute : ∀ v ∈ c.Ω, matrix_entry_analytic_analytic_matrix_valued_functions ℝ (fun v => ad D.L ℝ (c.pt v)) v := fun v h => .ad D.L (c.analytic.1 v h)
  have dl : ∀ (Λ : vec_2 D.n ℝ →ₗ[ℝ] sq_matrix D.n ℝ), ∀ v ∈ c.Ω, ∀ w,
      matrix_fderiv ℝ (fun v => Λ (c.pt v)) v w = Λ (fderiv ℝ c.pt v w) := fun Λ v h w => Matrix.ext fun i j =>
    congrArg (· w) ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ Λ)).hasFDerivAt.comp v
      (c.analytic.1 v h).differentiableAt.hasFDerivAt).fderiv
  refine ⟨⟨ρ, fun v => (2 : ℝ) • ad D.L ℝ (c.pt v), fun v => D.real_quadratic_operator (c.pt v), ⟨fun i j v h => (a_E_j_commute v h).smul 2 i j,
    fun i j v h => ((matrix_entry_analytic_analytic_matrix_valued_functions.const _).mul ((matrix_entry_analytic_analytic_matrix_valued_functions.const 1).add ((a_E_j_commute v h).e_is_idempotent.smul 2))).neg_2 i j⟩,
    fun v h => ⟨(X_subset_of_L (c.bij.1 v h).1).2, fun w => ?_⟩, fun γ v h => ?_, fun β hβ m => ?_⟩,
    fun γ => (to_transfer_data.1 γ 0).2, fun _ => rfl⟩
  · have y := X_subset_of_L (c.bij.1 v h).1
    have p : fderiv ℝ c.pt v w ∈ Lie.pp D.L (c.pt v) := pp_characterization.2 (by
      have := c.cr v h (I • w)
      rwa [c.cr v h w, mulVec_neg, neg_neg, smul_smul, I_mul_I, neg_one_smul, map_neg, eq_comm] at this)
    have e1 := ((u1 ℝ _ c.Ω).1 _ _ _ (fun v => ((-2 : ℝ) • transpose_relation D.L ℝ) * ad D.L ℝ (c.pt v)) (fun v => ad D.L ℝ (c.pt v))
      (fun i j v h => (matrix_entry_analytic_analytic_matrix_valued_functions.const _).mul (a_E_j_commute v h) i j) fun i j v h => a_E_j_commute v h i j).2 v h w
    rw [show matrix_fderiv ℝ (fun v => ad D.L ℝ (c.pt v)) v w = ad D.L ℝ _ from dl (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) v h w,
      show matrix_fderiv ℝ (fun v => ((-2 : ℝ) • transpose_relation D.L ℝ) * ad D.L ℝ (c.pt v)) v w = ((-2 : ℝ) • transpose_relation D.L ℝ) * ad D.L ℝ _ from
        dl (LinearMap.mulLeft ℝ _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) v h w] at e1
    have e2 : matrix_fderiv ℝ (fun v => D.real_quadratic_operator (c.pt v)) v w =
        matrix_fderiv ℝ (fun v => ((-2 : ℝ) • transpose_relation D.L ℝ) * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v)) v w := by
      rw [show (fun v => D.real_quadratic_operator (c.pt v)) = fun v => -transpose_relation D.L ℝ + ((-2 : ℝ) • transpose_relation D.L ℝ) * ad D.L ℝ (c.pt v) *
        ad D.L ℝ (c.pt v) from funext fun v => by
          rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, mul_add, mul_one, Matrix.mul_smul, pow_two, mul_assoc, Matrix.smul_mul, neg_add, neg_smul]]
      exact Matrix.ext fun i j => DFunLike.congr_fun (fderiv_const_add (𝕜 := ℝ) (x := v) (f := fun v =>
        ((-2 : ℝ) • transpose_relation D.L ℝ * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v) : sq_matrix D.n ℝ) i j) ((-transpose_relation D.L ℝ) i j)) w
    have g_inverse_lipschitz : matrix_fderiv ℝ (fun v => (2 : ℝ) • ad D.L ℝ (c.pt v)) v (I • w) = (2 : ℝ) • ad_linear_map_simultaneous_diagonalization_lie D.L ℝ _ :=
      dl ((2 : ℝ) • ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) v h (I • w)
    refine (e2.trans e1).trans (Eq.trans ?_ (congrArg (D.real_quadratic_operator (c.pt v) * ·) g_inverse_lipschitz).symm)
    rw [c.cr v h, map_neg, ← ad_eq_linear_map, ad_antisymmetry_lie_algebra_adjoint_properties, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, Matrix.mul_smul, neg_mul_neg, mul_assoc (transpose_relation D.L ℝ), mul_sub,
      ← mul_assoc _ (ad D.L ℝ (c.pt v)), cayley_transform_identity_cayley_transform_and_chart_properties y, ← mul_assoc _ (ad D.L ℝ (fderiv ℝ c.pt v w)), anticommutation_relation_anticommutation_and_eigenvalue_decomposition y p, neg_mul (_ * _),
      mul_assoc (ad D.L ℝ (fderiv ℝ c.pt v w)), cayley_transform_identity_cayley_transform_and_chart_properties y]
    simp only [mul_sub, mul_neg, neg_mul, Matrix.smul_mul, mul_assoc]
    module
  · have g := membership_implies_condition γ.2
    rw [extend_action_on_domain γ h]
    change (int_to_real_matrix_map (ρ γ))ᵀ * D.real_quadratic_operator (c.pt (a γ v)) * int_to_real_matrix_map (ρ γ) = D.real_quadratic_operator (c.pt v)
    rw [(to_transfer_data.1 γ v).1, (to_transfer_data.1 γ v).2, (c.bij.2 _ (group_action_preserves_subset g (c.bij.1 v h).1)).2.1]
    change (gl_int_to_matrix_R ℝ γ.1)ᵀ * -(transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ (gl_int_to_matrix_R ℝ γ.1 *ᵥ c.pt v) ^ 2)) * gl_int_to_matrix_R ℝ γ.1 = _
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (gl_int_to_matrix_R ℝ γ.1), add_mul, Matrix.smul_mul,
      ← (SemiconjBy.pow_right (ad_int_equivariance g (c.pt v)) 2).eq, one_mul, mul_add, Matrix.mul_smul, ← mul_assoc, M_invariant_under_int_symplectic g, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator,
      mul_add, mul_one, Matrix.mul_smul]
  · obtain ⟨C, k, h⟩ := scalar_form_under_central_commutation D (fun u => c.pt (β u)) (fun u hu => (c.bij.1 _ (m hu)).1)
      (AnalyticOnNhd.congr cocycle_ray_open (fun u hu => (linear_combination_of_evaluations c.B.mulVecLin _).comp (hβ u hu)) fun u hu => (co_composition_eq_B_mul c (m hu)).symm)
    obtain ⟨A, mem_A_zero_iff, hA⟩ := product_upper_set D.L (-transpose_relation D.L ℝ) 1
    obtain ⟨B, e_base_sequence, hB⟩ := product_upper_set D.L (-1) (transpose_relation D.L ℝ)⁻¹
    refine ⟨(A + B) * (1 + C ^ 2), k * 2, fun u hu i j => ?_⟩
    have y := X_subset_of_L (c.bij.1 _ (m hu)).1
    have b : 1 + ‖c.pt (β u)‖ ^ 2 ≤ (1 + C ^ 2) * entropy_bound_function u ^ (k * 2) := by
      rw [add_mul, one_mul, pow_mul, ← mul_pow]
      exact add_le_add (one_le_pow₀ (one_le_pow₀ (lam_ge_1 hu))) (pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2)
    change |D.real_quadratic_operator (c.pt (β u)) i j| ≤ _ ∧ |(D.real_quadratic_operator (c.pt (β u)))⁻¹ i j| ≤ _
    rw [inv_eq_left_inv (B := -1 * (1 + (2 : ℝ) • ad D.L ℝ (c.pt (β u)) ^ 2) * (transpose_relation D.L ℝ)⁻¹) (by
      rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_one_mul, neg_mul, neg_mul_neg, mul_assoc, nonsing_inv_mul_cancel_left _ _ (M_nonsingular D.mem).isUnit,
        cayley_transform_involution y]), data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, ← neg_mul, ← mul_one (-transpose_relation D.L ℝ * _), mul_assoc (A + B)]
    exact ⟨(hA _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity)),
      (hB _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity))⟩

variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ}

lemma commutator_in_span_toR (h : ∀ u ∈ U, ad D.L ℝ y *ᵥ int_to_rat_coe u ∈ real_span_lie U) : ∀ u ∈ real_span_lie U, ad D.L ℝ y *ᵥ u ∈ real_span_lie U := fun _ hu =>
  (Submodule.span_le (p := (real_span_lie U).comap (ad D.L ℝ y).mulVecLin)).2 (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) hu

lemma domain_membership_transitivity (h : D.compatible_tau_lie U y) (hx : x ∈ D.shifted_set U y) : D.compatible_tau_lie U x := ⟨hx.1, h.2.1, fun u hu => by
  have : ad D.L ℝ (int_to_rat_coe u) *ᵥ (x - y) ∈ real_span_lie U := commutator_in_span_toR (fun w hw => Submodule.subset_span ⟨_, h.2.1 u hu w hw, funext fun i => by
    simp [int_to_rat_coe, ad, mulVec, dotProduct, Matrix.sum_apply]⟩) _ hx.2
  rw [mulVec_sub, ad_antisymmetric_simultaneous_diagonalization_lie _ x, ad_antisymmetric_simultaneous_diagonalization_lie _ y] at this
  simpa using sub_mem (h.2.2 u hu) this⟩

lemma dimension_monotone_in_submodule (hy : y ∈ D.X) (h : D.compatible_tau_lie U x) : D.product_height U y ≤ D.product_height U x := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ x).mulVecLin.restrict
    (p := real_span_lie U ⊓ D.pp y) (q := real_span_lie U ⊓ D.pp x) fun u hu => ⟨commutator_in_span_toR h.2.2 u hu.1, u, rfl⟩)
    ((injective_iff_map_eq_zero _).2 fun ⟨u, _, w, e⟩ z => Subtype.ext (by_contra fun (u0 : u ≠ 0) => ?_)))
  have z : ad D.L ℝ x *ᵥ u = 0 := congrArg Subtype.val z
  have a : 0 < u ⬝ᵥ _ *ᵥ u := (X_subset_of_L h.1).2.dotProduct_mulVec_pos u0
  have b : 0 < u ⬝ᵥ _ *ᵥ u := (X_subset_of_L hy).2.dotProduct_mulVec_pos u0
  have t : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = -u := by
    rw [← e, mulVecLin_apply, mulVec_mulVec, cayley_transform_identity_cayley_transform_and_chart_properties (X_subset_of_L hy), neg_mulVec]
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero,
    add_zero, dotProduct_neg] at a
  rw [neg_mulVec, ← mulVec_mulVec, t, mulVec_neg, neg_neg] at b
  linarith

theorem hermitian_det_algebraic_integer (chart_data_nonempty : domain_topology_conditions) : analytic_disc_continuation := by
  intro D U y t₀ perturbed_matrix h₀ top_divides_y0 ev
  obtain ⟨c, -⟩ := chart_data_nonempty D
  obtain ⟨F, -, hF⟩ := left c
  have a1 := (differentiableOn_pi.2 perturbed_matrix.1).analyticOnNhd isOpen_ball
  have a2 : AnalyticOnNhd ℝ y (ball 0 1) := AnalyticOnNhd.congr isOpen_ball
    (fun t ht => (c.analytic.1 _ (c.bij.2 _ (perturbed_matrix.2.1 t ht)).1).comp_of_eq ((linear_combination_of_evaluations F _).comp (a1 t ht)).restrictScalars
      (hF _ (perturbed_matrix.2.1 t ht))) fun t ht => (congrArg c.pt (hF _ (perturbed_matrix.2.1 t ht))).trans (c.bij.2 _ (perturbed_matrix.2.1 t ht)).2.1
  have w : ∀ t ∈ ball (0 : ℂ) 1, y t - y t₀ ∈ real_span_lie U := fun t ht =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (y t - y t₀))
        (fun t ht => (linear_combination_of_evaluations φ _).comp ((a2 t ht).sub analyticAt_const)) (convex_ball _ _).isPreconnected h₀
        (ev.mono fun t ht => (Submodule.mem_dualAnnihilator _).1 hφ _ ht.2) ht
  have z := mem_ball_self (x := (0 : ℂ)) one_pos
  have n0 := domain_membership_transitivity top_divides_y0 ⟨perturbed_matrix.2.1 0 z, w 0 z⟩
  exact ⟨n0, (dimension_monotone_in_submodule n0.1 top_divides_y0).antisymm (dimension_monotone_in_submodule top_divides_y0.1 n0), fun t ht => ⟨perturbed_matrix.2.1 t ht, by
    simpa using sub_mem (w t ht) (w 0 z)⟩⟩

end almost_complex_lattice_automorphic.group_action_analytic_solution.cayley_transform_and_chart_properties
