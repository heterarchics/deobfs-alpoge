import Proofs.fisher_metric_correction
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open Filter Topology Metric Set
open scoped ContDiff

namespace growth_bounds_and_analytic_tools

theorem inv_2 {𝕜 V : Type} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] {m : WithTop ℕ∞}
    (m1 : 1 ≤ m) {f : V → V} {x : V} (h : ∀ᶠ z in 𝓝 x, ContDiffAt 𝕜 m f z) (i : Function.Injective (fderiv 𝕜 f x)) :
    (∀ᶠ z in 𝓝 x, Function.Injective (fderiv 𝕜 f z)) ∧ ∃ e : OpenPartialHomeomorph V V, ⇑e = f ∧ x ∈ e.source ∧
      ∀ᶠ y in 𝓝 (f x), ContDiffAt 𝕜 m e.symm y := by
  have := FiniteDimensional.complete 𝕜 V
  have m0 : m ≠ 0 := (zero_lt_one.trans_le m1).ne'
  have d0 : (fderiv 𝕜 f x).det ≠ 0 := (LinearEquiv.ofInjectiveEndo (fderiv 𝕜 f x).toLinearMap i).isUnit_det'.ne_zero
  have d : ∀ᶠ z in 𝓝 x, (fderiv 𝕜 f z).det ≠ 0 := (ContinuousLinearMap.continuous_det.continuousAt.comp
    (h.self_of_nhds.continuousAt_fderiv m0)).eventually_ne d0
  have s : HasStrictFDerivAt f ((fderiv 𝕜 f x).toContinuousLinearEquivOfDetNeZero d0 : V →L[𝕜] V) x :=
    h.self_of_nhds.hasStrictFDerivAt m0
  refine ⟨d.mono fun z q => ((fderiv 𝕜 f z).toContinuousLinearEquivOfDetNeZero q).injective, s.toOpenPartialHomeomorph f, rfl,
    s.mem_toOpenPartialHomeomorph_source, ?_⟩
  have ms := s.mem_toOpenPartialHomeomorph_source
  filter_upwards [((s.toOpenPartialHomeomorph f).tendsto_symm ms).eventually (h.and d),
    (s.toOpenPartialHomeomorph f).open_target.mem_nhds ((s.toOpenPartialHomeomorph f).map_source ms)] with y a b
  exact (s.toOpenPartialHomeomorph f).contDiffAt_symm (f₀' := (fderiv 𝕜 f _).toContinuousLinearEquivOfDetNeZero a.2) b
    (a.1.differentiableAt m0).hasFDerivAt a.1

theorem commuting_matrix_complex_lift {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {g : V → W} {t : V}
    (d : DifferentiableAt ℝ g t) (h : ∀ v, fderiv ℝ g t (Complex.I • v) = Complex.I • fderiv ℝ g t v) :
    DifferentiableAt ℂ g t := by
  refine (differentiableAt_iff_restrictScalars ℝ d).2 ⟨⟨⟨(fderiv ℝ g t).toLinearMap.toAddHom, fun a v => ?_⟩, (fderiv ℝ g t).2⟩, rfl⟩
  change fderiv ℝ g t (a • v) = a • fderiv ℝ g t v
  conv_lhs => rw [← Complex.re_add_im a, add_smul, mul_smul, map_add, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul, h]
  conv_rhs => rw [← Complex.re_add_im a, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

end growth_bounds_and_analytic_tools
open growth_bounds_and_analytic_tools

theorem implicit_function_local_solution_exists : implicit_function_local_solution := by
  intro n k F y₀ s hF hd hi
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let H : E n × E k × E n → E n × E k × E n := fun q => (q.1, q.2.1, F q)
  have hom_exists : ∀ q, ContDiffAt ℝ ∞ F q → ∀ w, fderiv ℝ H q w = (w.1, w.2.1, fderiv ℝ F q w) := fun q a w =>
    DFunLike.congr_fun (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp q hasFDerivAt_snd).prodMk
      (a.differentiableAt nz).hasFDerivAt)).fderiv w
  have ackermann_13 := hF.self_of_nhds.1
  obtain ⟨nat_log_eval, e, d_n_times_sum_squared_plus_one, e_operator_linear_combination, sum_is_type_fn⟩ := inv_2 one (f := H) (x := (y₀, s, y₀))
    (hF.mono fun q a => contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk a.1)) (by
      refine (injective_iff_map_eq_zero _).2 fun ⟨a, b, c⟩ z => ?_
      rw [hom_exists _ ackermann_13] at z
      obtain ⟨rfl, rfl, z⟩ : a = 0 ∧ b = 0 ∧ fderiv ℝ F (y₀, s, y₀) (a, b, c) = 0 := by simpa [Prod.ext_iff] using z
      have u := (HasFDerivAt.comp (f := fun y' => (y₀, s, y')) y₀ (ackermann_13.differentiableAt nz).hasFDerivAt
        ((hasFDerivAt_const y₀ y₀).prodMk ((hasFDerivAt_const s y₀).prodMk (hasFDerivAt_id y₀)))).fderiv
      have : c = 0 := (injective_iff_map_eq_zero _).1 hi c ((DFunLike.congr_fun u c).trans z)
      rw [this]; rfl)
  have H0 : H (y₀, s, y₀) = (y₀, s, 0) := by simp only [H, hd.self_of_nhds]
  let ι : E n × E k → E n × E k × E n := fun q => (q.1, q.2, 0)
  have h_cont_diff_2 : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have h_tendsto_12 : Tendsto ι (𝓝 (y₀, s)) (𝓝 (H (y₀, s, y₀))) := H0 ▸ h_cont_diff_2.continuous.tendsto _
  let φ : E n × E k → E n := fun q => (e.symm (ι q)).2.2
  have T_uniqueness : ∀ (q : E n × E k) y', (q.1, q.2, y') ∈ e.source → F (q.1, q.2, y') = 0 → y' = φ q := fun q y' a b => by
    have := e.left_inv a
    rw [d_n_times_sum_squared_plus_one] at this
    simp only [H, b] at this
    exact (congrArg (·.2.2) this).symm
  have phi_is_nonzero : φ (y₀, s) = y₀ := (T_uniqueness (y₀, s) y₀ e_operator_linear_combination hd.self_of_nhds).symm
  have h_cont_diff_eventually : ∀ᶠ q in 𝓝 (y₀, s), ContDiffAt ℝ ∞ φ q := (h_tendsto_12.eventually sum_is_type_fn).mono fun q a => (a.comp q h_cont_diff_2.contDiffAt).snd.snd
  have eventually_eq_zero_x : ∀ᶠ q in 𝓝 (y₀, s), F (q.1, q.2, φ q) = 0 :=
    (h_tendsto_12.eventually (e.open_target.mem_nhds (d_n_times_sum_squared_plus_one ▸ e.map_source e_operator_linear_combination))).mono fun q a => by
      have r := e.right_inv a
      rw [d_n_times_sum_squared_plus_one] at r
      have r1 : (e.symm (ι q)).1 = q.1 := congrArg (·.1) r
      have r2 : (e.symm (ι q)).2.1 = q.2 := congrArg (·.2.1) r
      have real_inequality_convexity : F (e.symm (ι q)) = 0 := congrArg (·.2.2) r
      rw [← r1, ← r2]
      exact real_inequality_convexity
  have tendsto_phi : Tendsto φ (𝓝 (y₀, s)) (𝓝 y₀) := by
    have := h_cont_diff_eventually.self_of_nhds.continuousAt.tendsto
    rwa [phi_is_nonzero] at this
  have theta_function_term_theta_series_analytic_framework : Tendsto (fun q : E n × E k => (q.1, q.2, φ q)) (𝓝 (y₀, s)) (𝓝 (y₀, s, y₀)) :=
    (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.tendsto _).prodMk_nhds tendsto_phi)
  have d1 : ∀ q, ContDiffAt ℝ ∞ φ q → fderiv ℝ (fun y => φ (y, q.2)) q.1 = fderiv ℝ φ q ∘L ContinuousLinearMap.inl ℝ _ _ :=
    fun q a => (HasFDerivAt.comp (f := fun y => (y, q.2)) q.1 (a.differentiableAt nz).hasFDerivAt
      (hasFDerivAt_prodMk_left q.1 q.2)).fderiv
  have cross_identity_one : fderiv ℝ φ (y₀, s) ∘L ContinuousLinearMap.inl ℝ _ _ = ContinuousLinearMap.id ℝ _ := by
    rw [← d1 _ h_cont_diff_eventually.self_of_nhds, ← fderiv_id (𝕜 := ℝ) (x := y₀)]
    refine EventuallyEq.fderiv_eq ?_
    have c : Continuous fun y : E n => (y, s, y) := by fun_prop
    filter_upwards [hd, (c.tendsto y₀).eventually (e.open_source.mem_nhds e_operator_linear_combination)] with y a b
    exact (T_uniqueness (y, s) y b a).symm
  have dt : ∀ᶠ q in 𝓝 (y₀, s), 0 < (fderiv ℝ φ q ∘L ContinuousLinearMap.inl ℝ _ _).det := by
    refine ContinuousAt.eventually_lt continuousAt_const (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((h_cont_diff_eventually.self_of_nhds.continuousAt_fderiv nz).clm_comp continuousAt_const)) ?_
    rw [cross_identity_one]
    simp [ContinuousLinearMap.det]
  obtain ⟨-, e', eK, es', -⟩ := inv_2 one (f := fun q => (φ q, q.2)) (x := (y₀, s)) (h_cont_diff_eventually.mono fun q a => a.prodMk contDiffAt_snd) (by
    refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ z => ?_
    rw [((h_cont_diff_eventually.self_of_nhds.differentiableAt nz).hasFDerivAt.prodMk hasFDerivAt_snd).fderiv] at z
    obtain ⟨z, rfl⟩ : fderiv ℝ φ (y₀, s) (a, b) = 0 ∧ b = 0 := by simpa [Prod.ext_iff] using z
    have : a = 0 := (DFunLike.congr_fun cross_identity_one a).symm.trans z
    rw [this]; rfl)
  have ho : ∀ᶠ q in 𝓝 (y₀, s), DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 := by
    filter_upwards [h_cont_diff_eventually, eventually_eq_zero_x.eventually_nhds, theta_function_term_theta_series_analytic_framework.eventually hF, theta_function_term_theta_series_analytic_framework.eventually nat_log_eval] with q a z f j
    have g : DifferentiableAt ℝ (fun t => φ (q.1, t)) q.2 := 
      DifferentiableAt.comp (g := φ) (f := fun t => (q.1, t)) q.2 (a.differentiableAt nz) (by fun_prop)
    have L := (f.2.hasFDerivAt.restrictScalars ℝ)
    set A := fderiv ℂ (fun r => F (q.1, r)) (q.2, φ q)
    have term_one_x : ∀ v, A (v, fderiv ℝ (fun t => φ (q.1, t)) q.2 v) = 0 := fun v => by
      have u := HasFDerivAt.comp (f := fun t => (t, φ (q.1, t))) q.2 L ((hasFDerivAt_id q.2).prodMk g.hasFDerivAt)
      have c : Continuous fun t : E k => (q.1, t) := by fun_prop
      have w := (hasFDerivAt_const (𝕜 := ℝ) (0 : E n) q.2).congr_of_eventuallyEq ((c.tendsto q.2).eventually z)
      exact DFunLike.congr_fun (u.unique w) v
    have total_scale : ∀ c, A (0, c) = 0 → c = 0 := fun c w => by
      have u := L.unique (HasFDerivAt.comp (f := fun r => (q.1, r)) (q.2, φ q) (f.1.differentiableAt nz).hasFDerivAt
        (hasFDerivAt_prodMk_right q.1 (q.2, φ q)))
      have := (injective_iff_map_eq_zero _).1 j (0, 0, c) (by
        rw [hom_exists _ f.1]
        exact Prod.ext rfl (Prod.ext rfl ((DFunLike.congr_fun u (0, c)).symm.trans w)))
      exact congrArg (·.2.2) this
    refine commuting_matrix_complex_lift g fun v => sub_eq_zero.1 (total_scale _ ?_)
    have := congrArg₂ (· - ·) (term_one_x (Complex.I • v)) (congrArg (Complex.I • ·) (term_one_x v))
    simp only [← map_smul, ← map_sub, Prod.smul_mk, Prod.mk_sub_mk, sub_self, smul_zero] at this
    exact this
  have matrix_divisibility_implies_subspace_preservation : Continuous fun r : (E n × E k) × E n => (r.1.1, r.1.2, r.2) := by fun_prop
  obtain ⟨D₀, D', approx_zero_diophantine_approximation_main_3, m0, o', m', sub⟩ := mem_nhds_prod_iff'.1 ((matrix_divisibility_implies_subspace_preservation.tendsto ((y₀, s), y₀)).eventually (e.open_source.mem_nhds e_operator_linear_combination))
  obtain ⟨D, hD, h_gamma_bound_8, squared_base_times_linear_param⟩ := _root_.eventually_nhds_iff.1 (h_cont_diff_eventually.and (eventually_eq_zero_x.and (dt.and (ho.and ((tendsto_phi.eventually (o'.mem_nhds m')).and
    (Eventually.and (approx_zero_diophantine_approximation_main_3.mem_nhds m0) (e'.open_source.mem_nhds es')))))))
  refine ⟨D, D', φ, h_gamma_bound_8, o', squared_base_times_linear_param, phi_is_nonzero, fun q a => (hD q a).1.contDiffWithinAt, fun q a => ?_,
    (eK ▸ e'.injOn).mono fun q a => (hD q a).2.2.2.2.2.2, ?_⟩
  · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, -⟩ := hD q a
    exact ⟨a_le_t_minus_invR_times_J_with_Q, d1 q a1 ▸ a3, iterated_double_bound_ackermann_five, fun y' b => ⟨T_uniqueness q y' (sub (mk_mem_prod iterate_ack_four_le_ack_six b)), fun r => r ▸ a2⟩⟩
  · have := e'.map_nhds_eq es'
    rw [eK] at this
    simp only [phi_is_nonzero] at this
    exact this.ge

end ideal_saturation_main_theorems.spectral_sl2_analytic
