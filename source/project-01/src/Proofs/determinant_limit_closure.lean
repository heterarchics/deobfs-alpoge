import Proofs.cone_bound_implication_chain

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private theorem determinant_of_linear_map_is_differentiable {m : ℕ} (M : complex_vector_main_multivariable_approximation N →ₗ[ℂ] complex_vector_main_multivariable_approximation m) :
    Differentiable ℂ fun B : Fin m → complex_vector_main_multivariable_approximation N => (Matrix.of fun a b => M (B b) a).det := by
  have hM : ∀ a b, Differentiable ℂ fun B : Fin m → complex_vector_main_multivariable_approximation N => M (B b) a := fun a b =>
    (differentiable_apply a).comp ((LinearMap.toContinuousLinearMap M).differentiable.comp (differentiable_apply b))
  have H_product_rule : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
      Differentiable ℂ fun B : Fin m → complex_vector_main_multivariable_approximation N => ∏ i ∈ s, M (B i) (σ i) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hM _ _).mul ih
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact Differentiable.fun_sum fun σ _ => (H_product_rule σ Finset.univ).const_smul _

private theorem linear_independence_iff_det_nonzero {m : ℕ} (M : complex_vector_main_multivariable_approximation N →ₗ[ℂ] complex_vector_main_multivariable_approximation m)
    {J B : Fin m → complex_vector_main_multivariable_approximation N} (left_kernel_of_one_minus_eps : (Matrix.of fun a b => M (J b) a).det ≠ 0)
    (hB : ∀ b, B b ∈ Submodule.span ℂ (Set.range J)) :
    LinearIndependent ℂ B ↔ (Matrix.of fun a b => M (B b) a).det ≠ 0 := by
  have key : ∀ A : Fin m → complex_vector_main_multivariable_approximation N,
      LinearIndependent ℂ (fun b => M (A b)) ↔ (Matrix.of fun a b => M (A b) a).det ≠ 0 := by
    intro A
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    rfl
  have h_indep_subset_2 := (key J).2 left_kernel_of_one_minus_eps
  rw [← key]
  refine ⟨fun hBi => hBi.map ?_, fun h => h.of_comp M⟩
  rw [Submodule.disjoint_def]
  intro v ratio_le_sum_cross h_eval_property
  have h_vec_mul_zero : v ∈ Submodule.span ℂ (Set.range J) := Submodule.span_le.2 (Set.range_subset_iff.2 hB) ratio_le_sum_cross
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_vec_mul_zero
  have hsum : ∑ i, w i • M (J i) = 0 := by simpa [map_sum, map_smul] using h_eval_property
  have hw := Fintype.linearIndependent_iff.1 h_indep_subset_2 w hsum
  simp [hw]

private theorem local_nonvanishing_function_on_pair (h_regularization : homogeneous_fiber_properties) (h_intro_43 : regularity_conditions) (C : Pair N n)
    {y₀ : complex_vector_main_multivariable_approximation N} (hy₀ : y₀ ∈ C.matrix_factorization_consequence) :
    ∃ G : complex_vector_main_multivariable_approximation N → ℂ, Differentiable ℂ G ∧ ∀ᶠ y in 𝓝[C.matrix_factorization_consequence] y₀, (y ∈ C.nondegenerate_locus ↔ G y ≠ 0) := by
  obtain ⟨-, -, hcone⟩ := h_regularization N n C.toCone
  obtain ⟨-, ⟨V, hV⟩, -, eventually_near_zero, hcover⟩ := hcone y₀ hy₀
  obtain ⟨χ, hχ, j_squared_eq_neg_one, left_kernel_of_one_minus_eps⟩ := eventually_near_zero V hV
  have h_embed_exists : χ 0 = y₀ := by simpa [analytic_jacobian_extension] using congrFun j_squared_eq_neg_one 0
  obtain ⟨⟨c₀, hc₀⟩, -⟩ := h_intro_43 N n C y₀ hy₀
  have h_indep_subset_2 : LinearIndependent ℂ (analytic_jacobian_extension χ 0) := j_squared_eq_neg_one ▸ hV.2.2
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ (analytic_jacobian_extension χ 0))
    (LinearMap.ker_eq_bot'.2 fun w hw => funext (Fintype.linearIndependent_iff.1 h_indep_subset_2 w
      (by simpa [Fintype.linearCombination_apply] using hw)))
  set Φ : (Fin (n + 1) → complex_vector_main_multivariable_approximation N) → ℂ := fun B => (Matrix.of fun a b => M (B b) a).det with hΦ
  have h_nat_degree_le : Differentiable ℂ Φ := determinant_of_linear_map_is_differentiable M
  have phi_zero : Φ (analytic_jacobian_extension χ 0) ≠ 0 := by
    have h1 : (Matrix.of fun a b => M (analytic_jacobian_extension χ 0 b) a) = 1 := by
      ext a b
      have h := LinearMap.congr_fun hM (Pi.single b 1)
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at h
      simp [h, Matrix.one_apply, Pi.single_apply]
    simp [hΦ, h1]
  have height_sum_bound_4 : ContinuousAt (analytic_jacobian_extension χ) 0 := by
    refine continuousAt_pi.2 (Fin.cases ?_ fun j => ?_)
    · simpa [analytic_jacobian_extension] using hχ.continuousAt
    · simp only [analytic_jacobian_extension, Fin.cons_succ]
      exact hχ.fderiv.continuousAt.clm_apply continuousAt_const
  have hW : ∀ᶠ t in 𝓝 (0 : complex_vector_main_multivariable_approximation n), Φ (analytic_jacobian_extension χ t) ≠ 0 ∧ C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) :=
    ((h_nat_degree_le.continuous.continuousAt.comp height_sum_bound_4).eventually_ne phi_zero).and left_kernel_of_one_minus_eps
  have box_extension_bound := hcover χ 0 hχ h_embed_exists left_kernel_of_one_minus_eps _ hW
  set F : complex_vector_main_multivariable_approximation N → Fin (n + 1) → complex_vector_main_multivariable_approximation N := fun y => Fin.cons y fun j => eval_polynomial_family C.field y (c₀ j) with hF
  have coefficients_realizable_as_mvpolynomials : ∀ p : MvPolynomial (Fin N) ℂ, Differentiable ℂ fun y : complex_vector_main_multivariable_approximation N => MvPolynomial.eval y p :=
    fun p => differentiableOn_univ.1 (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn
  have h_exists_f_2 : Differentiable ℂ F := by
    refine differentiable_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp [hF]
    · simp only [hF, Fin.cons_succ]
      exact differentiable_pi.2 fun l =>
        Differentiable.fun_sum fun i _ => (differentiable_const _).mul (coefficients_realizable_as_mvpolynomials _)
  have h_intro_var_37 : ∀ᶠ y in 𝓝 y₀, LinearIndependent ℂ (C.eval_variable_type y c₀) := by
    have hcont : Continuous fun y => C.eval_variable_type y c₀ := by
      refine continuous_pi (Fin.cases ?_ fun j => ?_)
      · simp only [Pair.eval_variable_type, Fin.cons_zero]
        exact continuous_pi fun a => MvPolynomial.continuous_eval _
      · simp only [Pair.eval_variable_type, Fin.cons_succ]
        exact continuous_pi fun l =>
          continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)
    exact hcont.continuousAt.eventually hc₀.2.eventually
  refine ⟨fun y => Φ (F y), h_nat_degree_le.comp h_exists_f_2, ?_⟩
  filter_upwards [box_extension_bound, nhdsWithin_le_nhds h_intro_var_37, self_mem_nhdsWithin] with y ⟨t, ⟨h_diff_det, chi_in_weighted_set⟩, c, hyc⟩ hli hy
  have last_component_3 := C.fibre y hy
  have htan : ∀ b, C.busemann_retraction_structure y (F y b) := by
    refine Fin.cases ?_ fun j => ?_
    · obtain ⟨c', hc', -⟩ := last_component_3.2.2.2.1
      have h := last_component_3.1 c'
      rw [hc'] at h
      exact h
    · exact last_component_3.1 (c₀ j)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (by simp [hyc])
  have h_deformation : ∀ b, F y b ∈ Submodule.span ℂ (Set.range (analytic_jacobian_extension χ t)) := fun b => by
    have h1 : C.busemann_retraction_structure (χ t) (F y b) := by
      have h := ((hcone y hy).1 c⁻¹ (inv_ne_zero hc)).2 _ (htan b)
      have h' : c⁻¹ • y = χ t := by rw [hyc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rwa [h'] at h
    exact (hcone (χ t) chi_in_weighted_set.1).2.2.1 _ chi_in_weighted_set _ h1
  rw [((h_intro_43 N n C y hy).2.1 c₀ ⟨hy, hli⟩).2]
  show C.matrix_submodule_retraction y (F y) ↔ Φ (F y) ≠ 0
  rw [← linear_independence_iff_det_nonzero M h_diff_det h_deformation]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, htan, h⟩⟩

private theorem lower_bound_limit_of_nonvanishing_functions {f : ℕ → ℂ → ℂ} {z₀ w : ℂ} {ρ m : ℝ} (hρ : 0 < ρ)
    (hf : ∀ᶠ i in atTop, DifferentiableOn ℂ (f i) (closedBall z₀ ρ) ∧ (∀ z ∈ closedBall z₀ ρ, f i z ≠ 0) ∧
      ∀ z ∈ sphere z₀ ρ, m ≤ ‖f i z‖)
    (hlim : Tendsto (fun i => f i z₀) atTop (𝓝 w)) : m ≤ ‖w‖ := by
  refine ge_of_tendsto hlim.norm ?_
  filter_upwards [hf] with i ⟨hd, kernel_nonzero, hs⟩
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (norm_nonneg _)
  have hinv : DiffContOnCl ℂ (fun z => (f i z)⁻¹) (ball z₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hρ.ne']
    exact hd.inv kernel_nonzero
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := m⁻¹)
    (fun z hz => by
      rw [frontier_ball z₀ hρ.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ hm (hs z hz))
    (subset_closure (mem_ball_self hρ))
  rw [norm_inv] at hle
  exact (inv_le_inv₀ (norm_pos_iff.2 (kernel_nonzero z₀ (mem_closedBall_self hρ.le))) hm).1 hle

private theorem eventually_in_or_out_of_set (h_regularization : homogeneous_fiber_properties) (h_intro_43 : regularity_conditions)
    (C : Pair N n) {X : ℕ → ℂ → complex_vector_main_multivariable_approximation N} {Y : ℂ → complex_vector_main_multivariable_approximation N} (hX : ∀ i, C.map_into_cone (X i))
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) (h_diff_at_11 : DifferentiableOn ℂ Y (ball 0 1))
    (h_y_in_weighted_set : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.matrix_factorization_consequence) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∀ᶠ z in 𝓝 z₀, Y z ∈ C.nondegenerate_locus) ∨ ∀ᶠ z in 𝓝 z₀, Y z ∉ C.nondegenerate_locus := by
  obtain ⟨G, hG, h_nonvanishing_2⟩ := local_nonvanishing_function_on_pair h_regularization h_intro_43 C (h_y_in_weighted_set z₀ hz₀)
  obtain ⟨ε, hε, h_nhds_within_witness⟩ := Metric.mem_nhdsWithin_iff.1 h_nonvanishing_2
  have h_continuous_ext : ContinuousAt Y z₀ := h_diff_at_11.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
  obtain ⟨r', hr', h_radius_witness⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz₀ : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1)
      (h_continuous_ext (ball_mem_nhds (Y z₀) (half_pos hε))))
  set r := r' / 2 with h_r_def
  have hr : 0 < r := half_pos hr'
  have hsub : ∀ z ∈ closedBall z₀ r, z ∈ ball (0 : ℂ) 1 ∧ Y z ∈ ball (Y z₀) (ε / 2) := fun z hz =>
    h_radius_witness (closedBall_subset_ball (half_lt_self hr') hz)
  have hunif : TendstoUniformlyOn X Y atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ (fun z hz => (hsub z hz).1)
      (isCompact_closedBall _ _)
  have hiff : ∀ y ∈ C.matrix_factorization_consequence, dist y (Y z₀) < ε → (y ∈ C.nondegenerate_locus ↔ G y ≠ 0) := fun y hy hd => h_nhds_within_witness ⟨hd, hy⟩
  have iterated_filter_iff_nonzero : ∀ z ∈ closedBall z₀ r, (Y z ∈ C.nondegenerate_locus ↔ G (Y z) ≠ 0) := fun z hz =>
    hiff _ (h_y_in_weighted_set z (hsub z hz).1) ((mem_ball.1 (hsub z hz).2).trans (half_lt_self hε))
  have h_analytic_eval_2 : AnalyticAt ℂ (fun z => G (Y z)) z₀ :=
    (hG.comp_differentiableOn h_diff_at_11).analyticAt (isOpen_ball.mem_nhds hz₀)
  rcases h_analytic_eval_2.eventually_eq_zero_or_eventually_ne_zero with h0 | kernel_nonzero
  · right
    filter_upwards [h0, closedBall_mem_nhds z₀ hr] with z hz hzr
    rw [iterated_filter_iff_nonzero z hzr]
    simpa using hz
  left
  suffices h_min_spec : G (Y z₀) ≠ 0 by
    filter_upwards [(hG.continuous.continuousAt.comp h_continuous_ext).eventually_ne h_min_spec, closedBall_mem_nhds z₀ hr]
      with z hz hzr
    exact (iterated_filter_iff_nonzero z hzr).2 hz
  obtain ⟨δ, hδ, h_delta_5⟩ := Metric.mem_nhdsWithin_iff.1 kernel_nonzero
  set ρ := min (δ / 2) r with rho_def_2
  have hρ : 0 < ρ := lt_min (half_pos hδ) hr
  have h_sphere_subset : ∀ z ∈ sphere z₀ ρ, G (Y z) ≠ 0 := by
    intro z hz
    have hzρ : dist z z₀ = ρ := mem_sphere.1 hz
    refine h_delta_5 ⟨?_, ?_⟩
    · rw [mem_ball, hzρ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro h
      rw [mem_singleton_iff.1 h, dist_self] at hzρ
      exact hρ.ne hzρ
  have hρr : closedBall z₀ ρ ⊆ closedBall z₀ r := closedBall_subset_closedBall (min_le_right _ _)
  have hcont : ContinuousOn (fun z => ‖G (Y z)‖) (sphere z₀ ρ) :=
    (hG.continuous.comp_continuousOn (h_diff_at_11.continuousOn.mono fun z hz =>
      (hsub z (hρr (sphere_subset_closedBall hz))).1)).norm
  obtain ⟨w, hw, is_min_on⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) hcont
  set m := ‖G (Y w)‖ with m_def
  have hm : 0 < m := norm_pos_iff.2 (h_sphere_subset w hw)
  have h_unipotent_radical_subgroup : UniformContinuousOn G (closedBall (Y z₀) ε) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hG.continuous.continuousOn
  obtain ⟨η, hη, h_delta_bound⟩ := Metric.uniformContinuousOn_iff.1 h_unipotent_radical_subgroup (m / 2) (half_pos hm)
  have h_approx_bound_6 := Metric.tendstoUniformlyOn_iff.1 hunif (min η (ε / 2)) (lt_min hη (half_pos hε))
  have v_le_bound_expr : m / 2 ≤ ‖G (Y z₀)‖ := by
    refine lower_bound_limit_of_nonvanishing_functions (f := fun i z => G (X i z)) hρ ?_
      ((hG.continuous.tendsto _).comp (hconv.tendsto_at hz₀))
    filter_upwards [h_approx_bound_6] with i hi
    have h_not_in_ideal_3 : ∀ z ∈ closedBall z₀ r, dist (X i z) (Y z₀) < ε := fun z hz =>
      calc dist (X i z) (Y z₀) ≤ dist (X i z) (Y z) + dist (Y z) (Y z₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          gcongr
          · rw [dist_comm]; exact (hi z hz).trans_le (min_le_right _ _)
          · exact mem_ball.1 (hsub z hz).2
        _ = ε := add_halves ε
    refine ⟨hG.comp_differentiableOn ((hX i).1.mono fun z hz => (hsub z (hρr hz)).1), fun z hz => ?_,
      fun z hz => ?_⟩
    · have opaque_X_property_from_group_data := (hX i).2 z (hsub z (hρr hz)).1
      exact (hiff _ opaque_X_property_from_group_data.1 (h_not_in_ideal_3 z (hρr hz))).1 opaque_X_property_from_group_data
    · have hz' := hρr (sphere_subset_closedBall hz)
      have hd : dist (G (Y z)) (G (X i z)) < m / 2 :=
        h_delta_bound _ (mem_closedBall.2 ((mem_ball.1 (hsub z hz').2).le.trans (half_le_self hε.le))) _
          (mem_closedBall.2 (h_not_in_ideal_3 z hz').le) ((hi z hz').trans_le (min_le_left _ _))
      have h_convolution_2 : m ≤ ‖G (Y z)‖ := is_min_on hz
      have := norm_sub_norm_le (G (Y z)) (G (X i z))
      rw [← dist_eq_norm] at this
      linarith
  exact norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm) v_le_bound_expr)

theorem limit_closure_of_admissible_main : prop_f_cone_bound_implication_chain := by
  intro h_regularization h_intro_43 N n C X Y hX hconv log_height_nonneg_5 h_analytic_closure
  have h_diff_at_11 : DifferentiableOn ℂ Y (ball 0 1) :=
    hconv.differentiableOn (Eventually.of_forall fun i => (hX i).1) isOpen_ball
  have h_y_in_weighted_set : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.matrix_factorization_consequence := by
    intro z hz
    refine ⟨log_height_nonneg_5 z hz, fun j => ?_⟩
    have h := ((MvPolynomial.continuous_eval (C.eqn j)).tendsto (Y z)).comp (hconv.tendsto_at hz)
    have h0 : ∀ i, MvPolynomial.eval (X i z) (C.eqn j) = 0 := fun i => ((hX i).2 z hz).1.2 j
    simp only [Function.comp_def, h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have ball_fun := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
    eventually_in_or_out_of_set h_regularization h_intro_43 C hX hconv h_diff_at_11 h_y_in_weighted_set hz
  refine ⟨h_diff_at_11, fun z hz => ?_⟩
  by_contra h_z_eq_neg_sum
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : ∀ᶠ w in 𝓝 z, Y w ∉ C.nondegenerate_locus := (ball_fun z hz).resolve_left fun h => h_z_eq_neg_sum h.self_of_nhds
  have eventually_in_filter : ∀ᶠ w in 𝓝 (0 : ℂ), Y w ∈ C.nondegenerate_locus :=
    (ball_fun 0 (mem_ball_self one_pos)).resolve_right fun h => h.self_of_nhds h_analytic_closure
  obtain ⟨w, -, hwu, hwv⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∈ C.nondegenerate_locus))
    (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∉ C.nondegenerate_locus)) (fun z hz => ball_fun z hz)
    ⟨0, mem_ball_self one_pos, eventually_in_filter⟩ ⟨z, hz, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩
  exact (hwv : ∀ᶠ w in 𝓝 w, Y w ∉ C.nondegenerate_locus).self_of_nhds (hwu : ∀ᶠ w in 𝓝 w, Y w ∈ C.nondegenerate_locus).self_of_nhds

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
