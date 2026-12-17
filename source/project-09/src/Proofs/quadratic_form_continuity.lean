import Proofs.viscosity_solution_equiv

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates.quadratic_form_homogeneity_continuity

theorem quadratic_form_matrix_scalar_mult {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (V : complex_vector_main_multivariable_approximation k) (r : ℝ) :
    product_upper_set M (r • V) = r ^ 2 * product_upper_set M V := by
  unfold product_upper_set
  have h1 : star (r • V) = r • star V := by
    ext i; simp [Pi.smul_apply]
  rw [h1]
  have h2 : M.mulVec (r • V) = r • M.mulVec V := by
    rw [← Complex.coe_smul, Matrix.mulVec_smul, Complex.coe_smul]
  rw [h2, smul_dotProduct, dotProduct_smul, smul_smul, Complex.smul_re]
  ring

theorem norm_scalar_homogeneity {k : ℕ} (V : complex_vector_main_multivariable_approximation k) (r : ℝ) : squared_norm_sum_main_multivariable_approximation (r • V) = r ^ 2 * squared_norm_sum_main_multivariable_approximation V := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

theorem bilinear_form_scalar_homogeneity_quadratic_form_homogeneity_continuity {N : ℕ} (y V : complex_vector_main_multivariable_approximation N) (r : ℝ) : normalized_schur_complement y (r • V) = r ^ 2 * normalized_schur_complement y V := by
  unfold normalized_schur_complement
  rw [norm_scalar_homogeneity, dotProduct_smul, norm_smul]
  simp [mul_pow]
  ring

theorem general_quadratic_scaling {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (r : ℝ) :
    complex_hessian_quadratic_form_main_multivariable_approximation f y (r • v) = r ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [smul_comm I r v]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem cone_function_scalar_homogeneity {N n : ℕ} (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y V : complex_vector_main_multivariable_approximation N) (r : ℝ) :
    C.submodule_x δ φ y (r • V) = r ^ 2 * C.submodule_x δ φ y V := by
  unfold cone_with_dual_gauss_kernel.submodule_x
  rw [quadratic_form_matrix_scalar_mult, bilinear_form_scalar_homogeneity_quadratic_form_homogeneity_continuity, general_quadratic_scaling]
  ring

theorem norm_continuity {k : ℕ} : Continuous (fun v : complex_vector_main_multivariable_approximation k => squared_norm_sum_main_multivariable_approximation v) := by
  unfold squared_norm_sum_main_multivariable_approximation; fun_prop

theorem continuous_map_B {N k : ℕ} : Continuous (fun B : Fin k → complex_vector_main_multivariable_approximation N => inner_product_of_up_maps_formula B) := by
  unfold inner_product_of_up_maps_formula
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

theorem cone_function_continuous_on_set (bound_result : weight_bound_properties) {N n : ℕ} (C : Cone N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ)
    (hφ : smooth_scale_invariant φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → complex_vector_main_multivariable_approximation N) (F : ℂ → ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) S)
    (hfr : ∀ p ∈ S, C.matrix_submodule_retraction (Y p.1 p.2) (F p.1 p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => weighted_log_potential δ φ (Y p.1 p.2) (F p.1 p.2)) S := by
  intro p hp
  obtain ⟨hy, -, hli⟩ := hfr p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : inner_product_of_up_maps_formula (F p.1 p.2) ≠ 0 := ((((bound_result N (n + 1)).1 (F p.1 p.2)).2.1).2 hli).ne'
  have hn : squared_norm_sum_main_multivariable_approximation (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold weighted_log_potential
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => inner_product_of_up_maps_formula (F q.1 q.2)) S p :=
    continuous_map_B.continuousAt.comp_continuousWithinAt (hF p hp)
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => squared_norm_sum_main_multivariable_approximation (Y q.1 q.2)) S p :=
    norm_continuity.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem continuous_matrix_vector_map {N : ℕ} :
    Continuous (fun p : (Fin N → Fin N → ℂ) × complex_vector_main_multivariable_approximation N => product_upper_set (Matrix.of p.1) p.2) := by
  unfold product_upper_set
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

theorem cone_function_continuous_on_sphere (h_norm_bound_4 : hermitian_majorant_and_circle_average) {N n : ℕ} (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (T : ℝ)
    (hφ : smooth_scale_invariant φ) (X : ℂ → complex_vector_main_multivariable_approximation N) B L (V : ℂ → complex_vector_main_multivariable_approximation N) (hX : C.bounded_orthonormal_frame T X B L) (hV : analytic_bounded_on_unit_ball T V) :
    ContinuousOn (fun z => C.submodule_x δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, h_continuous_on, hH⟩, -⟩ := h_norm_bound_4 N n C δ φ hφ
  have h_cone_admissibility : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.cone_set := fun z hz =>
    ((hX.1 z (sphere_subset_closedBall hz)).1).1
  have h_analytic_at_3 : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have h_continuous_on_6 : ContinuousOn (fun z => H (X z)) (sphere 0 1) := h_continuous_on.comp h_analytic_at_3 h_cone_admissibility
  have hq : ContinuousOn (fun z => product_upper_set (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    continuous_matrix_vector_map.comp_continuousOn (f := fun z => (H (X z), V z)) (h_continuous_on_6.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact ((hH (X z) (h_cone_admissibility z hz)).2 (V z))

theorem cone_approximation_bound_quadratic_form_homogeneity_continuity (h_norm_bound_4 : hermitian_majorant_and_circle_average) {N n : ℕ} (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (ρ T : ℝ)
    (hφ : smooth_scale_invariant φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) B L (V : ℂ → complex_vector_main_multivariable_approximation N) Y, C.bounded_orthonormal_frame T X B L → analytic_bounded_on_unit_ball T V →
      C.second_order_expansion ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.submodule_x δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.submodule_x δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, h_continuous_on, hH⟩, -⟩ := h_norm_bound_4 N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have h_t1_ge_one : 1 ≤ T₁ := le_max_right _ _
  have h_t1_pos_2 : 0 < T₁ := by linarith
  have t_le_max : T ≤ T₁ := le_max_left _ _
  set c₀ : ℝ := 1 / (2 * ((N : ℝ) + 1) * T₁) with hc₀
  have h_pos_n : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h_c0_pos : 0 < c₀ := by positivity
  have c0_eq_inv : 2 * c₀ = 1 / (((N : ℝ) + 1) * T₁) := by rw [hc₀]; field_simp
  have c0_le_t1 : c₀ ≤ T₁ := by
    have h1 : 1 / (((N : ℝ) + 1) * T₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
      nlinarith
    linarith
  set K : Set (complex_vector_main_multivariable_approximation N) := {y | (∀ j, MvPolynomial.eval y (C.eqn j) = 0) ∧ c₀ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * T₁} with hK
  have k_subset_finsupp : K ⊆ C.cone_set := fun y hy => ⟨fun h0 => by
      have := hy.2.1; rw [h0, norm_zero] at this; linarith, hy.1⟩
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h_intersection_eq : K = (⋂ j, {y : complex_vector_main_multivariable_approximation N | MvPolynomial.eval y (C.eqn j) = 0}) ∩
          ({y | c₀ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 2 * T₁}) := by
        ext y; simp [hK]
      rw [h_intersection_eq]
      exact (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    · exact (Metric.isBounded_closedBall (x := (0 : complex_vector_main_multivariable_approximation N)) (r := 2 * T₁)).subset fun y hy => by
        simpa using hy.2.2
  set S := K ×ˢ closedBall (0 : complex_vector_main_multivariable_approximation N) (T₁ + 1) with hS
  have hSc : IsCompact S := hKc.prod (isCompact_closedBall _ _)
  have h_continuous_on_5 : ContinuousOn (fun p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => product_upper_set (Matrix.of (H p.1)) p.2) S :=
    continuous_matrix_vector_map.comp_continuousOn (f := fun p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => (H p.1, p.2))
      (((h_continuous_on.mono k_subset_finsupp).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ₀, hδ₀, hU⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous h_continuous_on_5) η hη
  set K1 : ℝ := T₁ * (1 + ρ + ρ ^ 2) with h_k1_def
  set K0 : ℝ := T₁ * (1 + ρ) with h_k0_def
  have hK1 : 0 < K1 := by positivity
  have hK0 : 0 < K0 := by positivity
  set m : ℝ := min δ₀ (min c₀ 1) with h_half_dim
  have hm : 0 < m := lt_min hδ₀ (lt_min h_c0_pos one_pos)
  have h_m_le_delta : m ≤ δ₀ := min_le_left _ _
  have unitary_inverse_product : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ / 2) (m / (2 * (K1 + 4 * K0))), lt_min (by positivity) (by positivity), ?_⟩
  intro X B L V Y hX hV hY t ht z hz
  set s₀ := min (ρ / 2) (m / (2 * (K1 + 4 * K0))) with hs₀
  have h_min_le_left : s₀ ≤ ρ / 2 := min_le_left _ _
  have h_bound_ineq : s₀ * (2 * (K1 + 4 * K0)) ≤ m := by
    have := min_le_right (ρ / 2) (m / (2 * (K1 + 4 * K0)))
    rwa [le_div_iff₀ (by positivity)] at this
  have h_s_zero_pos : 0 < s₀ := lt_min (by positivity) (by positivity)
  have ht' : ‖t‖ < s₀ := by simpa using ht
  have h_sub : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have coordinate_satisfies_H : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨h_w_exists, W, R, hW, hR⟩ := hY
  have h_xc_apply : ‖X z‖ ≤ T := hX.2.1.2.1 z coordinate_satisfies_H
  have h_norm_bound_2 : ‖V z‖ ≤ T := hV.2.1 z coordinate_satisfies_H
  have h_final_3 : ‖W z‖ ≤ T := hW.2.1 z coordinate_satisfies_H
  have h_x_in_weighted_set : X z ∈ C.cone_set := (hX.1 z coordinate_satisfies_H).1.1
  have h_y_in_weighted_set : Y t z ∈ C.cone_set := (h_w_exists t h_sub z coordinate_satisfies_H).2
  have h_norm_lower_bound : 2 * c₀ ≤ ‖X z‖ := by
    have h1 := (hX.1 z coordinate_satisfies_H).2 0 0
    simp only [ite_true, Fin.cons_zero] at h1
    have hL : ‖L z‖ ≤ T := hX.2.2.2.2.1 z coordinate_satisfies_H
    have hle : (1 : ℝ) ≤ N * (T₁ * ‖X z‖) := by
      have h2 : ‖L z 0 ⬝ᵥ X z‖ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
      rw [h1, norm_one] at h2
      refine h2.trans ?_
      calc ∑ i, ‖L z 0 i‖ * ‖X z i‖ ≤ ∑ _i : Fin N, T₁ * ‖X z‖ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) h_t1_pos_2.le
            exact ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans (hL.trans t_le_max)
        _ = N * (T₁ * ‖X z‖) := by simp
    rw [c0_eq_inv, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (X z)]
  have h_approx_bound_9 : ∀ w ∈ ball (0 : ℂ) ρ, ‖Y w z - X z - w • V z‖ ≤ ‖w‖ ^ 2 * K0 := by
    intro w hw
    obtain ⟨h_choose_r, h_chain_a_bound, -⟩ := hR w hw
    have h_witness_14 : ‖R w z‖ ≤ T := h_choose_r.2.1 z coordinate_satisfies_H
    have h_norm_lt_rho : ‖w‖ < ρ := by simpa using hw
    rw [h_chain_a_bound z coordinate_satisfies_H]
    have heq : X z + w • V z + w ^ 2 • W z + w ^ 3 • R w z - X z - w • V z = w ^ 2 • W z + w ^ 3 • R w z := by
      abel
    rw [heq]
    calc ‖w ^ 2 • W z + w ^ 3 • R w z‖ ≤ ‖w‖ ^ 2 * T + ‖w‖ ^ 3 * T := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_final_3 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_witness_14 (by positivity)
      _ ≤ ‖w‖ ^ 2 * K0 := by
          rw [h_k0_def]
          have h0 : 0 ≤ ‖w‖ := norm_nonneg _
          have h3 : ‖w‖ ^ 3 * T ≤ ‖w‖ ^ 3 * T₁ := mul_le_mul_of_nonneg_left t_le_max (by positivity)
          have h4 : ‖w‖ ^ 3 * T₁ ≤ ‖w‖ ^ 2 * (ρ * T₁) := by
            calc ‖w‖ ^ 3 * T₁ = ‖w‖ ^ 2 * (‖w‖ * T₁) := by ring
              _ ≤ ‖w‖ ^ 2 * (ρ * T₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_norm_lt_rho.le h_t1_pos_2.le) (by positivity)
          have h5 : ‖w‖ ^ 2 * T ≤ ‖w‖ ^ 2 * T₁ := mul_le_mul_of_nonneg_left t_le_max (by positivity)
          nlinarith [pow_nonneg h0 2]
  have moller_column_decomposition : ‖Y t z - X z‖ ≤ ‖t‖ * K1 := by
    have h1 := h_approx_bound_9 t h_sub
    have h2 : ‖t • V z‖ ≤ ‖t‖ * T₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h_norm_bound_2.trans t_le_max) (norm_nonneg _)
    have h3 : ‖Y t z - X z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * K0 := by
      have : Y t z - X z = (Y t z - X z - t • V z) + t • V z := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have norm_le_rho : ‖t‖ ≤ ρ := by linarith
    refine h3.trans ?_
    rw [h_k1_def, h_k0_def]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left norm_le_rho (by positivity : (0 : ℝ) ≤ ‖t‖ * T₁ * (1 + ρ))]
  have h_diff_at_5 : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun w => Y w z) w := fun w hw =>
    ((h_w_exists w hw z coordinate_satisfies_H).1.comp (f := fun w : ℂ => (w, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hderiv : deriv (fun w => Y w z - X z - w • V z) t = deriv (fun w => Y w z) t - V z := by
    have := (((h_diff_at_5 t h_sub).hasDerivAt.sub_const (X z)).sub ((hasDerivAt_id t).smul_const (V z)))
    rw [one_smul] at this
    exact this.deriv
  have modular_difference_expression_derivative : ‖deriv (fun w => Y w z) t - V z‖ ≤ s₀ * (4 * K0) := by
    rw [← hderiv]
    have hdiff : DifferentiableOn ℂ (fun w => Y w z - X z - w • V z) (ball 0 ρ) := fun w hw =>
      (((h_diff_at_5 w hw).sub_const (X z)).sub (differentiableAt_id.smul_const (V z))).differentiableWithinAt
    have hsub : closedBall t s₀ ⊆ ball (0 : ℂ) ρ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w t
      linarith [norm_sub_norm_le w t]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h_s_zero_pos (hdiff.diffContOnCl_ball hsub)
      (C := (2 * s₀) ^ 2 * K0) (fun w hw => by
        have hwb := hsub (sphere_subset_closedBall hw)
        refine (h_approx_bound_9 w hwb).trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [mem_sphere, dist_eq_norm] at hw
        have : ‖w‖ ≤ 2 * s₀ := by linarith [norm_le_insert' w t, norm_sub_norm_le w t]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2)
    refine hc.trans (le_of_eq ?_)
    field_simp
    ring
  have s0_k1_bound : s₀ * K1 ≤ m / 2 := by nlinarith
  have h_scale_bound : s₀ * (4 * K0) ≤ m / 2 := by nlinarith
  have norm_mul_bound : ‖t‖ * K1 ≤ m / 2 := (mul_le_mul_of_nonneg_right ht'.le hK1.le).trans s0_k1_bound
  have h_pair_in_s_2 : (Y t z, deriv (fun w => Y w z) t) ∈ S := by
    refine ⟨⟨h_y_in_weighted_set.2, ?_, ?_⟩, ?_⟩
    · have := norm_sub_norm_le (X z) (Y t z)
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_insert' (Y t z) (X z)
      linarith
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' (deriv (fun w => Y w z) t) (V z)
      linarith
  have pair_in_set : (X z, V z) ∈ S := by
    refine ⟨⟨h_x_in_weighted_set.2, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [mem_closedBall, dist_zero_right]; linarith
  have hdist : dist (Y t z, deriv (fun w => Y w z) t) (X z, V z) < δ₀ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hlt := hU _ h_pair_in_s_2 _ pair_in_set hdist
  rw [Real.dist_eq] at hlt
  rw [(hH (Y t z) h_y_in_weighted_set).2, (hH (X z) h_x_in_weighted_set).2]
  linarith [le_abs_self (product_upper_set (Matrix.of (H (Y t z))) (deriv (fun w => Y w z) t) - product_upper_set (Matrix.of (H (X z))) (V z))]

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates.quadratic_form_homogeneity_continuity
