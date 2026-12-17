import Proofs.cone_bound_implication_chain
import Proofs.quadratic_form_continuity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.circle_average_estimates.pair_norm_continuity_bounds

variable {N n : ℕ}

private theorem norm_star_dot_product_bound {m : ℕ} (u v : Fin m → ℂ) : ‖u ⬝ᵥ v‖ ≤ m * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = m * (‖u‖ * ‖v‖) := by simp

theorem pair_norm_lower_bound (C : Pair N n) (T : ℝ) :
    ∃ r₀ > 0, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) c L, C.orthonormal_frame_condition T X c L → ∀ z ∈ closedBall (0 : ℂ) 1, r₀ ≤ ‖X z‖ := by
  set T₁ : ℝ := max T 1 with hT₁
  have h_t1_pos_2 : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set e : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation C.P := fun y a => MvPolynomial.eval y (C.euler a) with he
  have valued_unique_under_divisibility : Continuous e := continuous_pi fun a => MvPolynomial.continuous_eval _
  have he0 : e 0 = 0 := by
    funext a
    show MvPolynomial.eval 0 (C.euler a) = 0
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (C.degrees.2.2 a).coeff_eq_zero (by simp)
  set A : ℝ := (C.P : ℝ) * T₁ + 1 with hA
  have h_poly_coeff_nonneg : 0 < A := by positivity
  obtain ⟨r₀, hr₀, hr⟩ := Metric.continuousAt_iff.1 (valued_unique_under_divisibility.continuousAt (x := 0)) (1 / A) (by positivity)
  refine ⟨r₀, hr₀, fun X c L hX z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have hz_mem : ‖e (X z)‖ < 1 / A := by
    have := hr (x := X z) (by rw [dist_zero_right]; exact hlt)
    rwa [he0, dist_zero_right] at this
  have h1 := (hX.1 z hz).2 0 0
  simp only [ite_true] at h1
  have ratio_le_sum_cross : C.eval_variable_type (X z) (c z) 0 = e (X z) := by simp [Pair.eval_variable_type, he]
  rw [ratio_le_sum_cross] at h1
  have hL : ‖L z 0‖ ≤ T₁ := ((norm_le_pi_norm (L z) 0).trans (hX.2.2.2.2.1 z hz)).trans (le_max_left _ _)
  have h2 := norm_star_dot_product_bound (L z 0) (e (X z))
  rw [h1, norm_one] at h2
  have h3 : (C.P : ℝ) * (‖L z 0‖ * ‖e (X z)‖) ≤ C.P * (T₁ * (1 / A)) := by
    gcongr
  have h4 : (C.P : ℝ) * (T₁ * (1 / A)) < 1 := by
    have : (C.P : ℝ) * (T₁ * (1 / A)) = (C.P * T₁) / A := by ring
    rw [this, div_lt_one h_poly_coeff_nonneg, hA]; linarith
  linarith

theorem pair_continuous_on (bound_result_2 : weight_bound_properties) (C : Pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ)
    (hφ : smooth_scale_invariant φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → complex_vector_main_multivariable_approximation N) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hc : ContinuousOn (fun p : ℂ × ℂ => c p.2) S)
    (hb : ∀ p ∈ S, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (Y p.1 p.2) (c p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => C.weighted_log_potential δ φ (Y p.1 p.2) (c p.2)) S := by
  have complex_sign_to_zmod2 : Continuous (fun q : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation C.R) => C.eval_variable_type q.1 q.2) := by
    refine continuous_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simp only [Pair.eval_variable_type, Fin.cons_zero]
      exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
    · show Continuous fun q : complex_vector_main_multivariable_approximation N × (Fin n → complex_vector_main_multivariable_approximation C.R) => eval_polynomial_family C.value q.1 (q.2 j)
      unfold eval_polynomial_family
      refine continuous_pi fun l => continuous_finsetSum _ fun i _ => ?_
      have h := MvPolynomial.continuous_eval (C.value i l)
      fun_prop
  intro p hp
  obtain ⟨hy, hli⟩ := hb p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : quadratic_form_entry (C.eval_variable_type (Y p.1 p.2) (c p.2)) ≠ 0 := ((((bound_result_2 C.P (n + 1)).1 _).2.1).2 hli).ne'
  have hn : squared_norm_vector (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold Pair.weighted_log_potential
  have continuous_on_eval : ContinuousOn (fun q : ℂ × ℂ => C.eval_variable_type (Y q.1 q.2) (c q.2)) S :=
    complex_sign_to_zmod2.comp_continuousOn (f := fun q : ℂ × ℂ => (Y q.1 q.2, c q.2)) (hY.prodMk hc)
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => quadratic_form_entry (C.eval_variable_type (Y q.1 q.2) (c q.2))) S p :=
    ((quadratic_form_homogeneity_continuity.sum_transpose_symplectic_identity_continuity (N := C.P) (k := n + 1)).comp_continuousOn continuous_on_eval) p hp
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => squared_norm_vector (Y q.1 q.2)) S p :=
    quadratic_form_homogeneity_continuity.continuous_opaque_function.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem pair_continuous_on_sphere (h_norm_bound_6 : hermitian_metric_and_integral_formula) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (T : ℝ)
    (hφ : smooth_scale_invariant φ) (X : ℂ → complex_vector_main_multivariable_approximation N) c L (V : ℂ → complex_vector_main_multivariable_approximation N) (hX : C.orthonormal_frame_condition T X c L) (hV : analytic_bounded_on_unit_ball T V) :
    ContinuousOn (fun z => C.eval_2 δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, h_continuous_on, hH⟩, -⟩ := h_norm_bound_6 N n C δ φ hφ
  have h_cone_admissibility : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.matrix_factorization_consequence := fun z hz => (hX.1 z (sphere_subset_closedBall hz)).1
  have h_analytic_at_4 : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have h_continuous_on_6 : ContinuousOn (fun z => H (X z)) (sphere 0 1) := h_continuous_on.comp h_analytic_at_4 h_cone_admissibility
  have hq : ContinuousOn (fun z => product_upper_set (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    quadratic_form_homogeneity_continuity.continuous_matrix_vector_map.comp_continuousOn (f := fun z => (H (X z), V z)) (h_continuous_on_6.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact (hH (X z) (h_cone_admissibility z hz)).2 (V z)

theorem pair_derivative_approx (h_norm_bound_6 : hermitian_metric_and_integral_formula) (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (ρ T : ℝ)
    (hφ : smooth_scale_invariant φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) c L (V : ℂ → complex_vector_main_multivariable_approximation N) Y, C.orthonormal_frame_condition T X c L → analytic_bounded_on_unit_ball T V →
      C.good_family_structure ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.eval_2 δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.eval_2 δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, h_continuous_on, hH⟩, -⟩ := h_norm_bound_6 N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have h_t1_ge_one : 1 ≤ T₁ := le_max_right _ _
  have h_t1_pos_2 : 0 < T₁ := by linarith
  have t_le_max : T ≤ T₁ := le_max_left _ _
  obtain ⟨r₀, hr_zero, hr₀⟩ := pair_norm_lower_bound C.toPair T
  set c₀ : ℝ := min (r₀ / 2) T₁ with hc₀
  have h_c0_pos_2 : 0 < c₀ := lt_min (by positivity) h_t1_pos_2
  have c0_le_t1 : c₀ ≤ T₁ := min_le_right _ _
  set K : Set (complex_vector_main_multivariable_approximation N) := {y | (∀ j, MvPolynomial.eval y (C.eqn j) = 0) ∧ c₀ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * T₁} with hK
  have k_subset_finsupp : K ⊆ C.matrix_factorization_consequence := fun y hy => ⟨fun h0 => by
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
    quadratic_form_homogeneity_continuity.continuous_matrix_vector_map.comp_continuousOn (f := fun p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => (H p.1, p.2))
      (((h_continuous_on.mono k_subset_finsupp).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ₀, hδ₀, hU⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous h_continuous_on_5) η hη
  set K1 : ℝ := T₁ * (1 + ρ + ρ ^ 2) with h_k1_def_2
  set K0 : ℝ := T₁ * (1 + ρ) with h_k0_def
  have hK1 : 0 < K1 := by positivity
  have hK0 : 0 < K0 := by positivity
  set m : ℝ := min δ₀ (min c₀ 1) with h_half_dim
  have hm : 0 < m := lt_min hδ₀ (lt_min h_c0_pos_2 one_pos)
  have h_m_le_delta : m ≤ δ₀ := min_le_left _ _
  have unitary_inverse_product : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ / 2) (m / (2 * (K1 + 4 * K0))), lt_min (by positivity) (by positivity), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  set s₀ := min (ρ / 2) (m / (2 * (K1 + 4 * K0))) with hs₀
  have h_min_le_left_2 : s₀ ≤ ρ / 2 := min_le_left _ _
  have h_bound_ineq : s₀ * (2 * (K1 + 4 * K0)) ≤ m := by
    have := min_le_right (ρ / 2) (m / (2 * (K1 + 4 * K0)))
    rwa [le_div_iff₀ (by positivity)] at this
  have h_s_zero_pos : 0 < s₀ := lt_min (by positivity) (by positivity)
  have ht' : ‖t‖ < s₀ := by simpa using ht
  have h_sub_2 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have coordinate_satisfies_H : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨h_w_exists, W, R, hW, hR⟩ := hY
  have h_xc_apply : ‖X z‖ ≤ T := hX.2.1.2.1 z coordinate_satisfies_H
  have h_norm_bound_2 : ‖V z‖ ≤ T := hV.2.1 z coordinate_satisfies_H
  have h_final_6 : ‖W z‖ ≤ T := hW.2.1 z coordinate_satisfies_H
  have h_x_in_weighted_set : X z ∈ C.matrix_factorization_consequence := (hX.1 z coordinate_satisfies_H).1
  have h_y_in_weighted_set : Y t z ∈ C.matrix_factorization_consequence := (h_w_exists t h_sub_2 z coordinate_satisfies_H).2
  have h_norm_lower_bound : 2 * c₀ ≤ ‖X z‖ := by
    have := hr₀ X c L hX z coordinate_satisfies_H
    have : 2 * c₀ ≤ r₀ := by rw [hc₀]; linarith [min_le_left (r₀ / 2) T₁]
    linarith
  have h_approx_bound_11 : ∀ w ∈ ball (0 : ℂ) ρ, ‖Y w z - X z - w • V z‖ ≤ ‖w‖ ^ 2 * K0 := by
    intro w hw
    obtain ⟨h_choose_r, h_chain_a_bound, -⟩ := hR w hw
    have h_witness_26 : ‖R w z‖ ≤ T := h_choose_r.2.1 z coordinate_satisfies_H
    have h_norm_lt_rho : ‖w‖ < ρ := by simpa using hw
    rw [h_chain_a_bound z coordinate_satisfies_H]
    have heq : X z + w • V z + w ^ 2 • W z + w ^ 3 • R w z - X z - w • V z = w ^ 2 • W z + w ^ 3 • R w z := by
      abel
    rw [heq]
    calc ‖w ^ 2 • W z + w ^ 3 • R w z‖ ≤ ‖w‖ ^ 2 * T + ‖w‖ ^ 3 * T := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_final_6 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_witness_26 (by positivity)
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
    have h1 := h_approx_bound_11 t h_sub_2
    have h2 : ‖t • V z‖ ≤ ‖t‖ * T₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h_norm_bound_2.trans t_le_max) (norm_nonneg _)
    have h3 : ‖Y t z - X z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * K0 := by
      have : Y t z - X z = (Y t z - X z - t • V z) + t • V z := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have norm_le_rho : ‖t‖ ≤ ρ := by linarith
    refine h3.trans ?_
    rw [h_k1_def_2, h_k0_def]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left norm_le_rho (by positivity : (0 : ℝ) ≤ ‖t‖ * T₁ * (1 + ρ))]
  have h_diff_at_11 : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun w => Y w z) w := fun w hw =>
    ((h_w_exists w hw z coordinate_satisfies_H).1.comp (f := fun w : ℂ => (w, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hderiv : deriv (fun w => Y w z - X z - w • V z) t = deriv (fun w => Y w z) t - V z := by
    have := (((h_diff_at_11 t h_sub_2).hasDerivAt.sub_const (X z)).sub ((hasDerivAt_id t).smul_const (V z)))
    rw [one_smul] at this
    exact this.deriv
  have modular_difference_expression_derivative : ‖deriv (fun w => Y w z) t - V z‖ ≤ s₀ * (4 * K0) := by
    rw [← hderiv]
    have hdiff : DifferentiableOn ℂ (fun w => Y w z - X z - w • V z) (ball 0 ρ) := fun w hw =>
      (((h_diff_at_11 w hw).sub_const (X z)).sub (differentiableAt_id.smul_const (V z))).differentiableWithinAt
    have hsub : closedBall t s₀ ⊆ ball (0 : ℂ) ρ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w t
      linarith [norm_sub_norm_le w t]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h_s_zero_pos (hdiff.diffContOnCl_ball hsub)
      (C := (2 * s₀) ^ 2 * K0) (fun w hw => by
        have hwb := hsub (sphere_subset_closedBall hw)
        refine (h_approx_bound_11 w hwb).trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [mem_sphere, dist_eq_norm] at hw
        have : ‖w‖ ≤ 2 * s₀ := by linarith [norm_le_insert' w t, norm_sub_norm_le w t]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2)
    refine hc.trans (le_of_eq ?_)
    field_simp
    ring
  have s0_k1_bound : s₀ * K1 ≤ m / 2 := by nlinarith
  have h_scale_bound_4 : s₀ * (4 * K0) ≤ m / 2 := by nlinarith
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


end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.circle_average_estimates.pair_norm_continuity_bounds
