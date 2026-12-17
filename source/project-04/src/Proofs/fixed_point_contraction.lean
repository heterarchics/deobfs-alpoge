import Proofs.integral_operator_ode

noncomputable section

open Set Filter Topology intervalIntegral MeasureTheory

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.fixed_point_path_continuity

variable {N R : ℕ}

private def proj_icc_one : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

private def eval_fixed_endpoint (X : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))) (p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) : complex_vector_main_multivariable_approximation N :=
  fun l => X p l proj_icc_one

private def eval_at_one_continuous_linear : (Fin N → C(Icc (0 : ℝ) 1, ℂ)) →L[ℂ] complex_vector_main_multivariable_approximation N :=
  ContinuousLinearMap.pi fun l => (ContinuousMap.evalCLM (R := ℂ) proj_icc_one).comp (ContinuousLinearMap.proj l)

private theorem poly_eval_smul_linear (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (z : complex_vector_main_multivariable_approximation N) (a : ℂ) (c : complex_vector_main_multivariable_approximation R) :
    eval_polynomial_family F z (a • c) = a • eval_polynomial_family F z c := by
  funext l
  simp [eval_polynomial_family, Finset.mul_sum, mul_assoc]

private theorem compose_continuous (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : complex_vector_main_multivariable_approximation R) :
    Continuous fun z : complex_vector_main_multivariable_approximation N => eval_polynomial_family F z c :=
  continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval (F i l))

private theorem mul_mem_Icc_zero_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

section Family

variable {F : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {T ρ : ℝ}
  {X : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))}

private theorem fixed_point_path_component_eq
    (hX : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R), ‖y‖ < T → ‖c‖ < ρ →
      integral_operator_and_ode_map.integral_ode_map F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → integral_operator_and_ode_map.integral_ode_map F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (integral_operator_and_ode_map.integral_ode_map F (y, c)) (Metric.ball 0 (T + 1)))
    {y : complex_vector_main_multivariable_approximation N} {w : complex_vector_main_multivariable_approximation R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (l : Fin N) :
    X (y, (s : ℂ) • w) l proj_icc_one = X (y, w) l ⟨s, hs⟩ := by
  obtain ⟨hfix, hnorm, -, -⟩ := hX y w hy hw
  generalize h_x_def : X (y, w) = x at hfix hnorm ⊢
  let sc : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun τ => ⟨s * τ, mul_nonneg hs.1 τ.2.1, (mul_mem_Icc_zero_one hs τ.2).2⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let z : Fin N → C(Icc (0 : ℝ) 1, ℂ) := fun m => (x m).comp sc
  have hT : 0 ≤ T + 1 := (norm_nonneg _).trans hnorm.le
  have hz : ‖z‖ ≤ T + 1 := by
    refine (pi_norm_le_iff_of_nonneg hT).2 fun m => (ContinuousMap.norm_le _ hT).2 fun τ => ?_
    exact (ContinuousMap.norm_coe_le_norm (x m) (sc τ)).trans ((norm_le_pi_norm x m).trans hnorm.le)
  have theta_series_eq : ‖(s : ℂ) • w‖ < ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hw
  have hfz : integral_operator_and_ode_map.integral_ode_map F (y, (s : ℂ) • w) z = z := by
    funext m
    ext τ
    rw [integral_operator_and_ode_map.integral_ode_map_apply]
    have h_decomposition_5 : z m τ = x m ⟨s * τ, mul_nonneg hs.1 τ.2.1, (mul_mem_Icc_zero_one hs τ.2).2⟩ := rfl
    rw [h_decomposition_5, ← hfix, integral_operator_and_ode_map.integral_ode_map_apply]
    congr 1
    simp only
    have key := smul_integral_comp_mul_left (a := 0) (b := (τ : ℝ))
      (f := fun u => eval_polynomial_family F (fun m => x m (projIcc 0 1 zero_le_one u)) w m) s
    rw [mul_zero] at key
    rw [← key, ← intervalIntegral.integral_smul]
    refine integral_congr fun σ hσ => ?_
    rw [uIcc_of_le τ.2.1] at hσ
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans τ.2.2⟩
    have h_tendsto_zero_3 : s * σ ∈ Icc (0 : ℝ) 1 := mul_mem_Icc_zero_one hs hσ1
    have existence_special_eigenvector : (fun m => z m (projIcc 0 1 zero_le_one σ)) = fun m => x m (projIcc 0 1 zero_le_one (s * σ)) := by
      funext m
      rw [projIcc_of_mem _ hσ1, projIcc_of_mem _ h_tendsto_zero_3]
      rfl
    simp only [existence_special_eigenvector, poly_eval_smul_linear, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  have := (hX y _ hy theta_series_eq).2.2.1 z hz hfz
  rw [← this]
  show x l (sc proj_icc_one) = x l ⟨s, hs⟩
  congr 1
  exact Subtype.ext (mul_one s)

private theorem fixed_point_path_eval_eq
    (hX : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R), ‖y‖ < T → ‖c‖ < ρ →
      integral_operator_and_ode_map.integral_ode_map F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → integral_operator_and_ode_map.integral_ode_map F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (integral_operator_and_ode_map.integral_ode_map F (y, c)) (Metric.ball 0 (T + 1)))
    {y : complex_vector_main_multivariable_approximation N} {w : complex_vector_main_multivariable_approximation R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    eval_fixed_endpoint X (y, (s : ℂ) • w) = fun l => X (y, w) l (projIcc 0 1 zero_le_one s) := by
  funext l
  rw [projIcc_of_mem _ hs]
  exact fixed_point_path_component_eq hX hy hw s hs l

private theorem fixed_point_path_has_deriv_at
    (hX : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R), ‖y‖ < T → ‖c‖ < ρ →
      integral_operator_and_ode_map.integral_ode_map F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → integral_operator_and_ode_map.integral_ode_map F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (integral_operator_and_ode_map.integral_ode_map F (y, c)) (Metric.ball 0 (T + 1)))
    {y : complex_vector_main_multivariable_approximation N} {w : complex_vector_main_multivariable_approximation R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => eval_fixed_endpoint X (y, (s : ℂ) • w)) (eval_polynomial_family F (eval_fixed_endpoint X (y, (s₀ : ℂ) • w)) w) s₀ := by
  obtain ⟨hfix, -, -, -⟩ := hX y w hy hw
  let f : Fin N → ℝ → ℂ := fun l u => eval_polynomial_family F (fun m => X (y, w) m (projIcc 0 1 zero_le_one u)) w l
  have hf : ∀ l, Continuous (f l) := fun l =>
    (continuous_apply l).comp ((compose_continuous F w).comp
      (continuous_pi fun m => (X (y, w) m).continuous.comp continuous_projIcc))
  have heq : (fun s : ℝ => eval_fixed_endpoint X (y, (s : ℂ) • w)) =ᶠ[𝓝 s₀] fun s => fun l => y l + ∫ u in (0 : ℝ)..s, f l u := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    rw [fixed_point_path_eval_eq hX hy hw s (Ioo_subset_Icc_self hs)]
    funext l
    rw [← hfix, integral_operator_and_ode_map.integral_ode_map_apply, projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
  have hd : HasDerivAt (fun s : ℝ => fun l => y l + ∫ u in (0 : ℝ)..s, f l u) (fun l => f l s₀) s₀ :=
    hasDerivAt_pi.2 fun l => ((hf l).integral_hasStrictDerivAt 0 s₀).hasDerivAt.const_add (y l)
  have complex_sign_to_zmod2 : (fun l => f l s₀) = eval_polynomial_family F (eval_fixed_endpoint X (y, (s₀ : ℂ) • w)) w := by
    rw [fixed_point_path_eval_eq hX hy hw s₀ (Ioo_subset_Icc_self hs₀)]
  rw [← complex_sign_to_zmod2]
  exact hd.congr_of_eventuallyEq heq

end Family

theorem fixed_point_path_analytic (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ) (hρ : 0 < ρ)
    (X : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R), ‖y‖ < T → ‖c‖ < ρ →
      integral_operator_and_ode_map.integral_ode_map F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → integral_operator_and_ode_map.integral_ode_map F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (integral_operator_and_ode_map.integral_ode_map F (y, c)) (Metric.ball 0 (T + 1)))
    (han : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ X (y, c)) :
    (∀ y : complex_vector_main_multivariable_approximation N, ‖y‖ < T → (fun l => X (y, 0) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) = y) ∧
    ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R) (t : ℂ), ‖y‖ < T → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => fun l => X (y, s • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩)
        (eval_polynomial_family F (fun l => X (y, t • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) c) t := by
  have hE : ∀ (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ (eval_fixed_endpoint X) (y, c) := fun y c hy hc =>
    (eval_at_one_continuous_linear.analyticAt _).comp (han y c hy hc)
  refine ⟨fun y hy => ?_, fun y c t hy htc => ?_⟩
  · have h0 : ‖(0 : complex_vector_main_multivariable_approximation R)‖ < ρ := by simpa using hρ
    funext l
    obtain ⟨hfix, -⟩ := hX y 0 hy h0
    rw [← hfix, integral_operator_and_ode_map.integral_ode_map_apply]
    simp [eval_polynomial_family]
  have hchain : ∀ t : ℂ, ‖t • c‖ < ρ →
      HasDerivAt (fun s : ℂ => eval_fixed_endpoint X (y, s • c)) (fderiv ℂ (eval_fixed_endpoint X) (y, t • c) (0, c)) t := by
    intro t ht
    have opaque_X_property_from_group_data : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : complex_vector_main_multivariable_approximation N), c) t := by
      simpa using (hasDerivAt_const t y).prodMk ((hasDerivAt_id t).smul_const c)
    exact (hE y _ hy ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t opaque_X_property_from_group_data
  have norm_lt_rho_bound : ∀ w : complex_vector_main_multivariable_approximation R, ‖w‖ < ρ → ∀ s₀ ∈ Ioo (0 : ℝ) 1,
      fderiv ℂ (eval_fixed_endpoint X) (y, (s₀ : ℂ) • w) (0, w) = eval_polynomial_family F (eval_fixed_endpoint X (y, (s₀ : ℂ) • w)) w := by
    intro w hw s₀ hs₀
    have theta_series_eq : ‖(s₀ : ℂ) • w‖ < ρ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs₀.2.le) hw
    have opaque_X_property_from_group_data : HasDerivAt (fun s : ℝ => (y, (s : ℂ) • w)) ((0 : complex_vector_main_multivariable_approximation N), w) s₀ := by
      simpa using (hasDerivAt_const s₀ y).prodMk (((hasDerivAt_id s₀).ofReal_comp).smul_const w)
    have h1 := ((hE y _ hy theta_series_eq).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s₀ opaque_X_property_from_group_data
    exact h1.unique (fixed_point_path_has_deriv_at hX hy hw hs₀)
  have kernel_nonzero : ∀ t : ℂ, t ≠ 0 → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => eval_fixed_endpoint X (y, s • c)) (eval_polynomial_family F (eval_fixed_endpoint X (y, t • c)) c) t := by
    intro t ht htc
    have t_in_ideal : ‖t • c‖ < ρ := htc.trans (half_lt_self hρ)
    refine (hchain t t_in_ideal).congr_deriv ?_
    have hw : ‖((2 : ℂ) * t) • c‖ < ρ := by
      rw [← smul_smul, norm_smul]
      norm_num
      linarith
    have half_r_s_eq : (((1 / 2 : ℝ) : ℂ)) • (((2 : ℂ) * t) • c) = t • c := by
      rw [smul_smul]; congr 1; push_cast; ring
    have h := norm_lt_rho_bound _ hw (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [half_r_s_eq, poly_eval_smul_linear] at h
    have aeval_homogeneous_scaling_span_integrality_transcendence : ((0 : complex_vector_main_multivariable_approximation N), ((2 : ℂ) * t) • c) = ((2 : ℂ) * t) • ((0 : complex_vector_main_multivariable_approximation N), c) := by simp
    rw [aeval_homogeneous_scaling_span_integrality_transcendence, map_smul] at h
    exact smul_right_injective _ (mul_ne_zero two_ne_zero ht) h
  by_cases ht : t = 0
  · subst ht
    set G := fun s : ℂ => eval_fixed_endpoint X (y, s • c) with hG
    have h_taylor_error : ‖(0 : ℂ) • c‖ < ρ := by simpa using hρ
    have analytic_at_g : AnalyticAt ℂ G 0 := by
      have opaque_X_property_from_group_data : AnalyticAt ℂ (fun s : ℂ => (y, s • c)) 0 :=
        analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
      have hcomp : G = eval_fixed_endpoint X ∘ fun s : ℂ => (y, s • c) := rfl
      rw [hcomp]
      exact (hE y _ hy h_taylor_error).comp_of_eq opaque_X_property_from_group_data (by simp)
    have h_deriv_tendsto : Tendsto (deriv G) (𝓝[≠] 0) (𝓝 (deriv G 0)) :=
      analytic_at_g.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_tendsto_5 : Tendsto (fun s => eval_polynomial_family F (G s) c) (𝓝[≠] 0) (𝓝 (eval_polynomial_family F (G 0) c)) :=
      ((compose_continuous F c).continuousAt.comp analytic_at_g.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h_j_bound_5 : ∀ᶠ s : ℂ in 𝓝 0, ‖s • c‖ < ρ / 2 := by
      have hcont : Continuous fun s : ℂ => ‖s • c‖ := (continuous_id.smul continuous_const).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hρ))
    have heq : deriv G =ᶠ[𝓝[≠] 0] fun s => eval_polynomial_family F (G s) c := by
      filter_upwards [nhdsWithin_le_nhds h_j_bound_5, self_mem_nhdsWithin] with s hs hs0
      exact (kernel_nonzero s hs0 hs).deriv
    have hD : deriv G 0 = eval_polynomial_family F (G 0) c := tendsto_nhds_unique (h_deriv_tendsto.congr' heq) h_tendsto_5
    have := hchain 0 h_taylor_error
    rw [this.deriv.symm.trans hD] at this
    exact this
  · exact kernel_nonzero t ht htc

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.fixed_point_path_continuity
