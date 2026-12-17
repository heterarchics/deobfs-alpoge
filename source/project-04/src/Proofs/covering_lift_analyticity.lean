import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology Metric Complex

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)
open adelic_structure

variable {n : ℕ}

private def exponentiate_selected_components (S : Fin n → Prop) [DecidablePred S] (w : complex_vector_main_multivariable_approximation n) : complex_vector_main_multivariable_approximation n :=
  fun i => if S i then exp (w i) else w i

private def shift_selected_components_by_integer_multiples (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : complex_vector_main_multivariable_approximation n) : complex_vector_main_multivariable_approximation n :=
  fun i => if S i then w i + 2 * Real.pi * I * k i else w i

private lemma exponentiate_undoes_integer_shift (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : complex_vector_main_multivariable_approximation n) :
    exponentiate_selected_components S (shift_selected_components_by_integer_multiples S k w) = exponentiate_selected_components S w := by
  funext i
  by_cases h : S i
  · simp only [exponentiate_selected_components, shift_selected_components_by_integer_multiples, h, ↓reduceIte]
    rw [Complex.exp_add, show 2 * (Real.pi : ℂ) * I * (k i : ℂ) = (k i : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · simp [exponentiate_selected_components, shift_selected_components_by_integer_multiples, h]

private lemma integer_shift_is_continuous (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) :
    Continuous (shift_selected_components_by_integer_multiples S k) := by
  refine continuous_pi fun i => ?_
  by_cases h : S i
  · simp only [shift_selected_components_by_integer_multiples, h, ↓reduceIte]; fun_prop
  · simp only [shift_selected_components_by_integer_multiples, h, ↓reduceIte]; fun_prop

private lemma exponentiate_is_analytic_on_lines (S : Fin n → Prop) [DecidablePred S] (w v : complex_vector_main_multivariable_approximation n) :
    AnalyticAt ℂ (fun s : ℂ => exponentiate_selected_components S (w + s • v)) 0 := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  by_cases h : S i
  · simp only [exponentiate_selected_components, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [exponentiate_selected_components, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

private lemma exponentiate_is_analytic_everywhere (S : Fin n → Prop) [DecidablePred S] :
    AnalyticOnNhd ℂ (exponentiate_selected_components S) univ := by
  intro x _
  refine analyticAt_pi_iff.mpr fun i => ?_
  have hp : AnalyticAt ℂ (fun w : complex_vector_main_multivariable_approximation n => w i) x := (ContinuousLinearMap.proj (R := ℂ) i).analyticAt x
  by_cases h : S i
  · simp only [exponentiate_selected_components, h, ↓reduceIte]
    exact analyticAt_cexp.comp hp
  · simp only [exponentiate_selected_components, h, ↓reduceIte]
    exact hp

private lemma convex_preimage_ball_of_vanishing (S : Fin n → Prop) [DecidablePred S] (h_q : complex_vector_main_multivariable_approximation n) (ρ : ℝ)
    (h : ∀ i, S i → h_q i = 0) : Convex ℝ (exponentiate_selected_components S ⁻¹' ball h_q ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.mpr hρ, preimage_empty]; exact convex_empty
  intro x hx y hy a b ha hb hab
  simp only [mem_preimage, mem_ball, dist_pi_lt_iff hρ] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  by_cases hS : S i
  · simp only [exponentiate_selected_components, hS, ↓reduceIte, h i hS, dist_zero_right, Complex.norm_exp, Pi.add_apply, Pi.smul_apply,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hxi hyi ⊢
    rw [← Real.lt_log_iff_exp_lt hρ] at hxi hyi ⊢
    calc a * (x i).re + b * (y i).re < a * Real.log ρ + b * Real.log ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha')
              (mul_le_mul_of_nonneg_left hyi.le hb)
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi
      _ = Real.log ρ := by rw [← add_mul, hab, one_mul]
  · simp only [exponentiate_selected_components, hS, ↓reduceIte, Pi.add_apply, Pi.smul_apply, dist_eq_norm] at hxi hyi ⊢
    have : a • x i + b • y i - h_q i = a • (x i - h_q i) + b • (y i - h_q i) := by
      conv_lhs => rw [show h_q i = a • h_q i + b • h_q i by rw [← add_smul, hab, one_smul]]
      rw [smul_sub, smul_sub]; abel
    rw [this]
    calc ‖a • (x i - h_q i) + b • (y i - h_q i)‖ ≤ a * ‖x i - h_q i‖ + b * ‖y i - h_q i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · nlinarith [mul_lt_mul_of_pos_left hxi ha', mul_le_mul_of_nonneg_left hyi.le hb]
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi

private lemma eq_on_via_covering_lift {X Z G A : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace A] [Group G]
    [MulAction G Z] {π : Z → X} (hπ : Order.covering_group_action G π univ) {s : Set A} (hs : IsPreconnected s) {f g : A → Z}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : ∀ a ∈ s, π (f a) = π (g a)) {a₀ : A} (ha₀ : a₀ ∈ s)
    (he : f a₀ = g a₀) : EqOn f g s := by
  have hcov : IsCoveringMap π := fun x => hπ.covering x (mem_univ x)
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have := hcov.eq_of_comp_eq (g₁ := s.domRestrict f) (g₂ := s.domRestrict g) hf.domRestrict hg.domRestrict
    (funext fun a => hfg a a.2) ⟨a₀, ha₀⟩ he
  intro a ha
  exact congrFun this ⟨a, ha⟩

private lemma factorization_via_valuation {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), f s = s ^ analyticOrderNatAt f 0 * u s := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    have := (h.and (nhdsWithin_le_nhds ht)).exists
    obtain ⟨s, hs, hs'⟩ := this
    exact hs hs'
  obtain ⟨u, hu, hu0, hfu⟩ := (hf.analyticOrderAt_eq_natCast).1 (Nat.cast_analyticOrderNatAt htop).symm
  exact ⟨u, hu, hu0, hfu.mono fun s hs => by simpa [smul_eq_mul] using hs⟩

private lemma analytic_loop_winding_lift (S : Fin n → Prop) [DecidablePred S] (ζ : ℂ → complex_vector_main_multivariable_approximation n) (hζ : AnalyticAt ℂ ζ 0)
    (hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w : ℝ → complex_vector_main_multivariable_approximation n, Continuous w ∧
      (∀ θ, exponentiate_selected_components S (w θ) = ζ (circleMap 0 r θ)) ∧
        w (2 * Real.pi) = shift_selected_components_by_integer_multiples S (fun i => analyticOrderNatAt (fun s => ζ s i) 0) (w 0) := by
  set k : Fin n → ℕ := fun i => analyticOrderNatAt (fun s => ζ s i) 0 with hk
  have h_root_of_unity : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := analyticAt_pi_iff.1 hζ
  have hex : ∀ i, ∃ u : ℂ → ℂ, S i → AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), ζ s i = s ^ k i * u s := by
    intro i
    by_cases hi : S i
    · obtain ⟨u, h1, h2, h3⟩ := factorization_via_valuation (h_root_of_unity i) (hS i hi)
      exact ⟨u, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hi⟩
  choose u hu using hex
  have box_extension_bound : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s ∧ ∀ i, S i →
      (ζ s i = s ^ k i * u i s ∧ ContinuousAt (u i) s ∧ u i s / u i 0 ∈ slitPlane) := by
    refine (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt).and ?_
    rw [eventually_all]
    intro i
    by_cases hi : S i
    · obtain ⟨h1, h2, h3⟩ := hu i hi
      have h_swap_in_slit_plane : ∀ᶠ s in 𝓝 (0 : ℂ), u i s / u i 0 ∈ slitPlane := by
        have ht : Tendsto (fun s => u i s / u i 0) (𝓝 0) (𝓝 (u i 0 / u i 0)) :=
          h1.continuousAt.tendsto.div_const _
        rw [div_self h2] at ht
        exact ht (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
      filter_upwards [h3, h1.eventually_analyticAt, h_swap_in_slit_plane] with s hs1 pfaffian_as_determinant_of_submatrix h_unit_valuation_2 _
      exact ⟨hs1, pfaffian_as_determinant_of_submatrix.continuousAt, h_unit_valuation_2⟩
    · exact Eventually.of_forall fun s h => absurd h hi
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 box_extension_bound
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  have hmem : ∀ θ : ℝ, dist (circleMap 0 r θ) 0 < r₁ := by
    intro θ
    rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have existence_special_eigenvector := fun θ => hball (hmem θ)
  refine ⟨fun θ i => if S i then (k i : ℂ) * ((Real.log r : ℂ) + θ * I) +
      (log (u i 0) + log (u i (circleMap 0 r θ) / u i 0)) else ζ (circleMap 0 r θ) i, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      refine (show Continuous fun θ : ℝ => (k i : ℂ) * ((Real.log r : ℂ) + θ * I) by fun_prop).continuousAt.add ?_
      refine continuousAt_const.add (ContinuousAt.clog ?_ ((existence_special_eigenvector θ).2 i hi).2.2)
      exact (((existence_special_eigenvector θ).2 i hi).2.1.comp (continuous_circleMap 0 r).continuousAt).div_const _
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      exact (continuous_apply i).continuousAt.comp ((existence_special_eigenvector θ).1.comp (continuous_circleMap 0 r).continuousAt)
  · intro θ
    funext i
    simp only [exponentiate_selected_components]
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      obtain ⟨h1, -, h3⟩ := (existence_special_eigenvector θ).2 i hi
      have hu0 : u i 0 ≠ 0 := (hu i hi).2.1
      rw [h1, exp_add, exp_add, exp_log hu0, exp_log (slitPlane_ne_zero h3), exp_nat_mul, exp_add,
        ← ofReal_exp, Real.exp_log hr.1, circleMap, zero_add]
      field_simp
    · simp [hi]
  · funext i
    simp only [shift_selected_components_by_integer_multiples]
    have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    by_cases hi : S i
    · simp only [hi, ↓reduceIte, hper]
      push_cast
      ring
    · simp only [hi, ↓reduceIte, hper]

private lemma eventually_punctured_to_circle {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, p (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  refine hp ?_ (circleMap_ne_center hr.1.ne')
  simpa [abs_of_pos hr.1] using hr.2

theorem main_result_prop_implication_f : implication_multidisk_lift_to_local_conjugacy := by
  intro monodromy_covering_lifts h_monodromy_lift n X _ U A T θ a hU hT hθ hA h_q h_30
  classical
  obtain ⟨h_intro_var_5, hr, threshold_bound_2⟩ := hT
  obtain ⟨ρ₁, h_psi_prop_4, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds h_30)
  have aeval_height_bound_height_valuation_bounds : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < ρ₁ ∧ ∀ i, h_q i ≠ 0 → ρ ≤ ‖h_q i‖ := by
    have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ρ₁ := nhdsWithin_le_nhds (eventually_lt_nhds h_psi_prop_4)
    refine (eventually_mem_nhdsWithin.mono fun ρ (h : 0 < ρ) => h).and (hlt.and ?_)
    exact (eventually_all.2 fun i => by
        by_cases h0 : h_q i = 0
        · exact Eventually.of_forall fun _ h => (h h0).elim
        · have hlt' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ‖h_q i‖ := nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 h0))
          exact hlt'.mono fun _ h _ => h.le)
  obtain ⟨ρ, h_delta_bound_4, rho_cont_diff, norm_lt_rho⟩ := aeval_height_bound_height_valuation_bounds.exists
  let S : Fin n → Prop := fun i => 0 < a i ∧ h_q i = 0
  let E := exponentiate_selected_components S
  let O := E ⁻¹' ball h_q ρ
  let hh : complex_vector_main_multivariable_approximation n → ℂ := fun w => MvPolynomial.eval (E w) T.V.Δ
  let P := {w ∈ O | hh w ≠ 0}
  let x : complex_vector_main_multivariable_approximation n → X := T.ι ∘ E
  have h_special_derivation : Continuous E := continuousOn_univ.mp (exponentiate_is_analytic_everywhere S).continuousOn
  have h_existence : ∀ w ∈ O, E w ∈ ball T.c (2 * T.r) := fun w hw => hball (ball_subset_ball rho_cont_diff.le hw)
  have vanishing_membership : ∀ w ∈ P, E w ∈ T.base_preimage := fun w hw => ⟨h_existence w hw.1, hw.2⟩
  have is_open_union : IsOpen O := isOpen_ball.preimage h_special_derivation
  have convex_o : Convex ℝ O := convex_preimage_ball_of_vanishing S h_q ρ fun _ hi => hi.2
  have hdiff : DifferentiableOn ℂ hh O :=
    (((AnalyticOnNhd.eval_mvPolynomial T.V.Δ).comp (exponentiate_is_analytic_everywhere S) (mapsTo_univ _ _)).mono
      (subset_univ _)).differentiableOn
  have hxc : ContinuousOn x P := threshold_bound_2.2.1.comp h_special_derivation.continuousOn vanishing_membership
  have kernel_witness_2 : ∀ w ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), hh (w + s • v) ≠ 0) →
      monodromy_group_property A.G A.π (fun s => x (w + s • v)) (· = 1) := by
    intro w hw v fatou_component
    have hD : admissible_analytic_path T fun s => E (w + s • v) := by
      refine ⟨exponentiate_is_analytic_on_lines S w v, by simpa using h_existence w hw, ?_⟩
      have h_comap_bound : ∀ᶠ s in 𝓝[≠] (0 : ℂ), w + s • v ∈ O := by
        apply nhdsWithin_le_nhds
        have : ContinuousAt (fun s : ℂ => w + s • v) 0 := by fun_prop
        exact this.preimage_mem_nhds (by simpa using is_open_union.mem_nhds hw)
      filter_upwards [fatou_component, h_comap_bound] with s hs1 pfaffian_as_determinant_of_submatrix
      exact ⟨h_existence _ pfaffian_as_determinant_of_submatrix, hs1⟩
    obtain ⟨h_intro_b, add_order_eq_n⟩ := h_monodromy_lift n X U T θ a _ hU ⟨h_intro_var_5, hr, threshold_bound_2⟩ hθ hD
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, a i * analyticOrderNatAt (fun s : ℂ => E (w + s • v) i) 0 = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with ha | ha
      · simp [ha]
      have kernel_nonzero : E (w + (0 : ℂ) • v) i ≠ 0 := by
        simp only [zero_smul, add_zero, E, exponentiate_selected_components]
        split_ifs with hS
        · exact exp_ne_zero _
        · have h_root_of_unity : h_q i ≠ 0 := fun h => hS ⟨ha, h⟩
          have hd : dist (E w i) (h_q i) < ρ := (dist_le_pi_dist _ _ i).trans_lt (mem_ball.mp hw)
          simp only [E, exponentiate_selected_components, hS, ↓reduceIte] at hd
          intro h0
          rw [h0, dist_zero_left] at hd
          exact absurd (norm_lt_rho i h_root_of_unity) (not_le.2 hd)
      have han : AnalyticAt ℂ (fun s : ℂ => E (w + s • v) i) 0 :=
        analyticAt_pi_iff.mp (exponentiate_is_analytic_on_lines S w v) i
      simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr kernel_nonzero]
    have hmono := hA _ _ h_intro_b add_order_eq_n
    simp only [house_zero_eq_zero_house_function_and_theta_polynomials, Nat.cast_zero, Finset.sum_const_zero, neg_zero, iff_true] at hmono
    exact hmono
  obtain ⟨z₀, hz₀⟩ := A.principal.surj (x 0) (mem_univ _)
  obtain ⟨lift_exists_4, hlift⟩ := monodromy_covering_lifts n X A.Z A.G A.π x O hh A.principal is_open_union convex_o hdiff hxc kernel_witness_2
  obtain ⟨τ, h_scaling_factor, -, h_tau_prop⟩ := hlift 0 z₀ hz₀
  have hshift : ∀ k : Fin n → ℕ, ∃ g : A.G, ∀ w ∈ P, τ (shift_selected_components_by_integer_multiples S k w) = g • τ w := by
    intro k
    by_cases kernel_nonzero : P.Nonempty
    · obtain ⟨w₀, hw₀⟩ := kernel_nonzero
      have aeval_in_k0 : MapsTo (shift_selected_components_by_integer_multiples S k) P P := by
        intro w hw
        simpa [P, O, hh, E, exponentiate_undoes_integer_shift] using hw
      obtain ⟨g, hg, -⟩ := A.principal.trans (τ w₀) (τ (shift_selected_components_by_integer_multiples S k w₀)) (mem_univ _)
        (by rw [h_tau_prop, h_tau_prop]; simp [x, E, exponentiate_undoes_integer_shift])
      refine ⟨g, fun w hw => eq_on_via_covering_lift A.principal lift_exists_4 (h_scaling_factor.comp (integer_shift_is_continuous S k).continuousOn aeval_in_k0)
        ((A.principal.cont g).comp_continuousOn h_scaling_factor) ?_ hw₀ hg.symm hw⟩
      intro w' _
      simp [h_tau_prop, A.principal.inv, x, E, exponentiate_undoes_integer_shift]
    · exact ⟨1, fun w hw => (kernel_nonzero ⟨w, hw⟩).elim⟩
  choose g hg using hshift
  refine ⟨ρ, h_delta_bound_4, fun v => g fun i => v i / a i, ?_⟩
  intro ζ hζ h_surj_prop
  obtain ⟨diophantine_homogeneity, -, trans_degree_result⟩ := hζ
  have hk : shift_selected_components_by_integer_multiples S (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) =
      shift_selected_components_by_integer_multiples S fun i => analyticOrderNatAt (fun s => ζ s i) 0 := by
    funext w i
    by_cases hS : S i
    · simp [shift_selected_components_by_integer_multiples, hS, Nat.mul_div_cancel_left _ hS.1]
    · simp [shift_selected_components_by_integer_multiples, hS]
  have hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0 := by
    intro i hi
    obtain ⟨C, hC⟩ := hθ
    filter_upwards [trans_degree_result] with s hs h0
    have h1 := (hC _ hs).1
    rw [Ne, inv_eq_zero, Finset.prod_eq_zero_iff] at h1
    exact h1 ⟨i, Finset.mem_univ _, by rw [h0, zero_pow hi.1.ne']⟩
  have box_extension_bound : ∀ᶠ s in 𝓝 (0 : ℂ), ζ s ∈ ball h_q ρ :=
    diophantine_homogeneity.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h_surj_prop)
  unfold dynamical_system_data.subadditive_monotone_function_weight_system_pairing_2
  filter_upwards [analytic_loop_winding_lift S ζ diophantine_homogeneity hS, eventually_punctured_to_circle (trans_degree_result.and (nhdsWithin_le_nhds box_extension_bound))]
    with r nonvanishing_log_representation hr γ h_continuous_3 h_gamma_prop g' hg'
  obtain ⟨w, hwc, pow_in_set, exists_lift_with_decomposition⟩ := nonvanishing_log_representation
  have e_circle_map : ∀ θ, E (w θ) = ζ (circleMap 0 r θ) := pow_in_set
  have hwP : ∀ θ, w θ ∈ P := fun θ => ⟨by simpa [O, e_circle_map] using (hr θ).2, by simpa [hh, e_circle_map] using (hr θ).1.2⟩
  have h_continuous_map : ContinuousOn (fun θ => τ (w θ)) (Icc 0 (2 * Real.pi)) :=
    h_scaling_factor.comp hwc.continuousOn fun θ _ => hwP θ
  have h_pi_tau_eq : ∀ θ, A.π (τ (w θ)) = T.ι (ζ (circleMap 0 r θ)) := fun θ => by simp [h_tau_prop, x, e_circle_map]
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 (by positivity)
  obtain ⟨h₀, hh₀, -⟩ := A.principal.trans (τ (w 0)) (γ 0) (mem_univ _) (by rw [h_gamma_prop 0 h0, h_pi_tau_eq]; rfl)
  have heq := eq_on_via_covering_lift A.principal isPreconnected_Icc h_continuous_3 ((A.principal.cont h₀).comp_continuousOn h_continuous_map)
    (fun θ hθ => by
      show A.π (γ θ) = A.π (h₀ • τ (w θ))
      rw [A.principal.inv, h_gamma_prop θ hθ, h_pi_tau_eq]; rfl) h0 hh₀.symm
    (right_mem_Icc.2 (by positivity))
  have multi_index_state_construction : τ (w (2 * Real.pi)) = g (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) := by
    rw [exists_lift_with_decomposition, ← hk]
    exact hg _ _ (hwP 0)
  rw [isConj_iff]
  refine ⟨h₀, ?_⟩
  have h1 : (h₀ * g fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) = (g' * h₀) • τ (w 0) := by
    rw [mul_smul, mul_smul, ← multi_index_state_construction, hh₀, ← hg', heq]
    rfl
  have h2 := (A.principal.trans (τ (w 0)) ((g' * h₀) • τ (w 0)) (mem_univ _) (A.principal.inv _ _)).unique h1 rfl
  rw [h2, mul_inv_cancel_right]

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
