import Proofs.box_twist_implication_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology
open bounded_height_framework.height_bound_conjectures_2.Order

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private lemma closed_set_of_convex_hull {X : Type} (C : structure_with_polynomial_data X 1) : IsClosed (discriminant_zero_set C) := by
  have h : Continuous fun t : ℂ => MvPolynomial.eval (frame_point_map t) C.Δ :=
    (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
  exact isClosed_eq h continuous_const

private lemma continuous_on_laplacian {w : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hw : ContDiffOn ℝ 2 w s) :
    ContinuousOn (complex_laplacian_of_log_norm_sq w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  unfold complex_laplacian_of_log_norm_sq
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma circle_map_avoids_set {X ι : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {β : ι → Option ℂ}
    {e : ι → ℕ} {σ : ι → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hC : C.chart_parametrization_condition β e σ r₀)
    (hb : ∀ c, b = some c → c ∈ discriminant_zero_set C) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) : circle_map_with_pole b r θ ∉ discriminant_zero_set C := by
  intro h
  obtain ⟨hr₀, hsep, -, -⟩ := hC
  obtain ⟨h1, h2⟩ := hsep (circle_map_with_pole b r θ) h
  cases b with
  | none =>
    have hn : ‖circle_map_with_pole none r θ‖ = r⁻¹ := by
      simp [circle_map_with_pole, norm_circleMap_zero, abs_of_pos hr]
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr'
    rw [hn] at h1
    linarith
  | some c =>
    have hc : MvPolynomial.eval (fun _ => c) C.Δ = 0 := hb c rfl
    have hn : ‖c - circle_map_with_pole (some c) r θ‖ = r := by
      show ‖c - circleMap c r θ‖ = r
      rw [norm_sub_rev, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    have kernel_nonzero : c ≠ circle_map_with_pole (some c) r θ := by
      intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      have h0 : ‖c - circle_map_with_pole (some c) r θ‖ = 0 := by rw [sub_eq_zero.2 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, norm_zero]
      linarith
    have := h2 c hc kernel_nonzero
    rw [hn] at this
    linarith

private lemma circle_map_in_domain {e : ℕ} {r r₀ : ℝ} (he : 0 < e) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) :
    circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ ∈ punctured_disk e r₀ := by
  have hρ : 0 < r ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hr _
  have hn : ‖circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ‖ = r ^ ((e : ℝ)⁻¹) := by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hn
    exact hρ.ne' hn.symm
  · rw [hn, Real.rpow_inv_natCast_pow hr.le he.ne']
    exact hr'

private lemma cont_diff_circle_composition (β : Option ℂ) (e : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ContDiff ℝ 1 fun θ => branch_map β e (circleMap 0 ρ θ) := by
  cases β with
  | none =>
    simp only [branch_map, Option.elim]
    refine ((contDiff_circleMap 0 ρ).pow e).inv fun θ => pow_ne_zero _ ?_
    intro h0
    have hn := norm_circleMap_zero ρ θ
    rw [h0, norm_zero] at hn
    exact hρ (abs_eq_zero.1 hn.symm)
  | some c =>
    simp only [branch_map, Option.elim]
    exact contDiff_const.add ((contDiff_circleMap 0 ρ).pow e)

private lemma cont_diff_one_of_option_complex (b : Option ℂ) {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ 1 (circle_map_with_pole b r) := by
  cases b with
  | none =>
    have : circle_map_with_pole none r = fun θ => (circleMap 0 r θ)⁻¹ := rfl
    rw [this]
    refine (contDiff_circleMap 0 r).inv fun θ h0 => ?_
    have hn := norm_circleMap_zero r θ
    rw [h0, norm_zero] at hn
    exact hr (abs_eq_zero.1 hn.symm)
  | some c => exact contDiff_circleMap c r

private lemma tendsto_rpow_inv_at_zero {e : ℕ} (he : 0 < e) :
    Tendsto (fun r : ℝ => r ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have coroot_commutes_with_other_e : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 (e : ℝ)⁻¹ (Or.inr coroot_commutes_with_other_e.le)).tendsto
    rw [Real.zero_rpow coroot_commutes_with_other_e.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma sum_sqrt_mul_le_card_sqrt_sum_mul {X : Type} {F : Set X} (hF : F.Finite) {μ : X → ℝ}
    (hμ : ∀ x ∈ F, 0 ≤ μ x) {c : ℝ} (hc : 0 ≤ c) :
    ∑ᶠ x ∈ F, √(μ x) * c ≤ F.ncard * (√(∑ᶠ x ∈ F, μ x) * c) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    Set.ncard_eq_toFinset_card F hF]
  have key : ∀ x ∈ hF.toFinset, √(μ x) * c ≤ √(∑ y ∈ hF.toFinset, μ y) * c := by
    intro x hx
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hc
    exact Finset.single_le_sum (fun y hy => hμ y ((Set.Finite.mem_toFinset hF).1 hy)) hx
  calc ∑ x ∈ hF.toFinset, √(μ x) * c ≤ ∑ _x ∈ hF.toFinset, √(∑ y ∈ hF.toFinset, μ y) * c :=
        Finset.sum_le_sum key
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma finsum_continuous_linear_map_apply {X : Type} {F : Set X} (hF : F.Finite) (a : X → ℂ →L[ℝ] ℝ) (v : ℂ) :
    (∑ᶠ x ∈ F, a x) v = ∑ᶠ x ∈ F, a x v := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    FunLike.coe_sum, Finset.sum_apply]

private lemma interval_integral_mono {f g : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hg : IntervalIntegrable g volume 0 l)
    (hle : ∀ θ ∈ Icc 0 l, f θ ≤ g θ) (hg0 : ∀ θ ∈ Icc 0 l, 0 ≤ g θ) :
    ∫ θ in (0 : ℝ)..l, f θ ≤ ∫ θ in (0 : ℝ)..l, g θ := by
  by_cases hf : IntervalIntegrable f volume 0 l
  · exact intervalIntegral.integral_mono_on hl hf hg hle
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hl hg0

theorem implication_prop_three : implication_box_twist_to_asymptotic_sum := by
  intro f_is_additive order_weight_props_3 circle_integral_prop implication_box_twist X Z G T _ _ _ _ _ C π c w μ a u k β e σ r₀ m b hC hπ hconn
    h_log_bound_10 h_rotation_invariant hb
  obtain ⟨ha, hμ, hμ0, hW, -, hessian_zero⟩ := order_weight_props_3 X Z G T C π c w μ a u hC hπ hconn
  have threshold_bound_2 := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars 1 X C hC).2.1
  have aeval_height_bound_height_valuation_bounds := Filter.eventually_all.2 fun i =>
    (tendsto_rpow_inv_at_zero (h_log_bound_10.2.2.1 i).1).eventually (h_rotation_invariant i)
  filter_upwards [aeval_height_bound_height_valuation_bounds, Ioo_mem_nhdsGT h_log_bound_10.1] with r h_mem_7 hr
  have hI : ∀ i ∈ Finset.univ.filter (fun i => β i = b),
      |(∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
          (deriv (fun θ => branch_map b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ)) - m i| ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
          ‖deriv (fun θ => branch_map b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    intro i hi
    have hβ : β i = b := (Finset.mem_filter.1 hi).2
    obtain ⟨he, -, hcont, hσ⟩ := h_log_bound_10.2.2.1 i
    have hρ : 0 < r ^ ((e i : ℝ)⁻¹) := Real.rpow_pos_of_pos hr.1 _
    have hmem := circle_map_in_domain he hr.1 hr.2
    refine implication_box_twist X Z G T C π c w μ a u (fun θ => σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
      (fun θ => branch_map b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) (2 * Real.pi) (m i) hC hπ hconn
      Real.two_pi_pos ?_ (cont_diff_circle_composition b (e i) hρ.ne') ?_ ?_ (h_mem_7 i)
    · exact hcont.comp_continuous (continuous_circleMap 0 _) hmem
    · intro θ
      obtain ⟨h1, h2⟩ := hσ _ (hmem θ)
      exact ⟨h1, hβ ▸ h2⟩
    · exact (periodic_circleMap 0 (r ^ ((e i : ℝ)⁻¹))).comp (σ i)
  have spectrum_map_composition_2 : circle_integral_of_form (fun t v => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), a x v) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
        (deriv (fun θ => branch_map b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ) := by
    refine circle_integral_prop X C k β e σ r₀ r (fun x => ⇑(a x)) b h_log_bound_10 hr.1 hr.2 hb ?_ ?_
    · exact (ha.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
    · intro x v l _
      exact (a x).map_smul l v
  have zmod_two_2 : circle_integral_of_form (fun t v => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), √(μ x) * ‖v‖) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
        ‖deriv (fun θ => branch_map b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    refine circle_integral_prop X C k β e σ r₀ r (fun x v => √(μ x) * ‖v‖) b h_log_bound_10 hr.1 hr.2 hb ?_ ?_
    · exact (Real.continuous_sqrt.comp_continuousOn (hμ.comp continuousOn_fst fun p hp => hp.1)).mul
        (continuous_norm.comp continuous_snd).continuousOn
    · intro x v l hl
      simp only [norm_smul, Real.norm_of_nonneg hl]
      ring
  have hA : circle_integral_of_form (fun t => ⇑(∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), a x)) b r =
      circle_integral_of_form (fun t v => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), a x v) b r := by
    unfold circle_integral_of_form
    congr 1
    funext θ
    exact finsum_continuous_linear_map_apply (hC.2.2.2 _) a _
  have hB : circle_integral_of_form (fun t v => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), √(μ x) * ‖v‖) b r ≤
      C.max_fiber_cardinality * circle_integral_of_form (fun t v => √(complex_laplacian_of_log_norm_sq (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), w x) t) * ‖v‖) b r := by
    have w_continuous_on := continuous_on_laplacian (closed_set_of_convex_hull C).isOpen_compl hW
    have h_iterate_succ := cont_diff_one_of_option_complex b hr.1.ne'
    have hnot := circle_map_avoids_set h_log_bound_10 hb hr.1 hr.2
    unfold circle_integral_of_form
    rw [← intervalIntegral.integral_const_mul]
    refine interval_integral_mono Real.two_pi_pos.le ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((Real.continuous_sqrt.comp (w_continuous_on.comp_continuous h_iterate_succ.continuous hnot)).mul
        (h_iterate_succ.continuous_deriv le_rfl).norm)
    · intro θ _
      have ht := hnot θ
      dsimp only
      rw [(hessian_zero _ ht).1, ← threshold_bound_2 (frame_point_map (circle_map_with_pole b r θ)) ht]
      exact sum_sqrt_mul_le_card_sqrt_sum_mul (hC.2.2.2 _) (fun x hx => hμ0 x hx.1) (norm_nonneg _)
    · intro θ _
      positivity
  rw [hA, spectrum_map_composition_2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hI).trans ?_)
  rw [← zmod_two_2]
  exact hB

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
