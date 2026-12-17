import Proofs.adic_valuation_chain

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

private lemma bounded_composition_implies_log_coefficient_zero {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : log_growth_condition_height_bound_conjectures_3 σ φ a)
    (hb : ∃ C, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s)| ≤ C) : a = 0 := by
  by_contra ha
  obtain ⟨c, hc⟩ := h
  obtain ⟨C, hC⟩ := hb
  have nonvanishing_log_representation : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    simp_rw [Real.log_pow]
    exact ((Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by norm_num))
  have habs : Tendsto (fun s : ℂ => |a| * |Real.log (‖s‖ ^ 2)|) (𝓝[≠] 0) atTop :=
    (tendsto_abs_atBot_atTop.comp nonvanishing_log_representation).const_mul_atTop (abs_pos.2 ha)
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2⟩ := (hc.and (hC.and (habs.eventually_gt_atTop (c + C)))).exists
  have : |a * Real.log (‖s‖ ^ 2)| ≤ c + C := by
    calc |a * Real.log (‖s‖ ^ 2)| = |φ (σ s) - (φ (σ s) - a * Real.log (‖s‖ ^ 2))| := by ring_nf
      _ ≤ |φ (σ s)| + |φ (σ s) - a * Real.log (‖s‖ ^ 2)| := abs_sub _ _
      _ ≤ c + C := by linarith
  rw [abs_mul] at this
  linarith

variable {X : Type} [TopologicalSpace X]

private lemma continuous_composition_yields_witness (A : dynamical_system_data X) {τ : ℂ → X} {P : A.G → Prop}
    (hτ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt τ s) (h : A.subadditive_monotone_function_weight_system_pairing_2 τ P) : ∃ g, P g := by
  obtain ⟨ε, hε, hcont⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hτ)
  have h_j_bound_5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε ∧ 0 < r :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)).and self_mem_nhdsWithin
  obtain ⟨r, hr, hrε, hr0⟩ := (h.and h_j_bound_5).exists
  have h_deriv_bound_7 : ∀ t : ℝ, ContinuousAt τ (circleMap 0 r t) := fun t => hcont
    (by rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr0]; exact hrε)
    (by rw [mem_compl_singleton_iff, ← norm_ne_zero_iff, norm_circleMap_zero]; exact (abs_pos.2 hr0.ne').ne')
  let L : C(unitInterval, X) := ⟨fun t => τ (circleMap 0 r (2 * Real.pi * t)), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := τ ∘ circleMap 0 r) ((h_deriv_bound_7 _).comp (continuous_circleMap 0 r).continuousAt)
      (continuous_const.mul continuous_subtype_val).continuousAt⟩
  have block_to_move_alt : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  obtain ⟨z, hz⟩ := A.principal.surj (L 0) trivial
  obtain ⟨Γ, hΓ, -⟩ := block_to_move_alt.exists_path_lifts L z hz.symm
  let γ : ℝ → A.Z := fun θ => Γ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))
  have hγ : Continuous γ := Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))
  have h_gamma_prop : ∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = τ (circleMap 0 r θ) := by
    intro θ hθ
    have hmem : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hθ.1 (by positivity)
      · rw [div_le_one (by positivity)]; exact hθ.2
    have := congrFun hΓ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))
    simp only [Function.comp, L, ContinuousMap.coe_mk, projIcc_of_mem _ hmem] at this
    rw [mul_div_cancel₀ _ (by positivity)] at this
    simp only [γ, projIcc_of_mem _ hmem]
    exact this
  have h_log_bound_14 : A.π (γ (2 * Real.pi)) = A.π (γ 0) := by
    rw [h_gamma_prop _ ⟨by positivity, le_rfl⟩, h_gamma_prop _ ⟨le_rfl, by positivity⟩, ← zero_add (2 * Real.pi),
      periodic_circleMap]
  obtain ⟨g, hg, -⟩ := A.principal.trans (γ 0) (γ (2 * Real.pi)) trivial h_log_bound_14
  exact ⟨g, hr γ hγ.continuousOn h_gamma_prop g hg.symm⟩

private lemma linear_cocycle_condition_forces_zero (A : dynamical_system_data X) {m : ℝ} (h : A.has_linear_cocycle m 1) : m = 0 := by
  obtain ⟨l, hl, b, hb⟩ := h
  have := hb A.t₀
  simp only [one_pow, one_smul, left_eq_add, mul_eq_zero, Nat.cast_eq_zero] at this
  exact this.resolve_left (by omega)

variable {Y : Type} [TopologicalSpace Y]

private lemma chart_witnesses_global_property {C : structure_with_polynomial_data Y 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y}
    {r : ℝ} (hE : C.chart_parametrization_condition β e σ r) (i : Fin k) : C.power_series_interpolation_condition (σ i) := by
  obtain ⟨hr, -, h_log_bound_14, -⟩ := hE
  obtain ⟨he, -, hcont, hmaps⟩ := h_log_bound_14 i
  have hopen : IsOpen (punctured_disk (e i) r) :=
    isOpen_compl_singleton.inter (isOpen_lt (continuous_norm.pow (e i)) continuous_const)
  have box_extension_bound : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_disk (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := by
      have : Continuous fun s : ℂ => ‖s‖ ^ e i := by fun_prop
      exact this.continuousAt.eventually_lt continuousAt_const (by simp [zero_pow he.ne', hr])
    exact (eventually_nhdsWithin_of_eventually_nhds h0).and self_mem_nhdsWithin |>.mono
      fun s hs => ⟨hs.2, hs.1⟩
  refine ⟨box_extension_bound.mono fun s hs => ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmaps s hs).1⟩, fun j => ?_⟩
  have h_meromorphic_on : MeromorphicAt (branch_map (β i) (e i)) 0 := by
    cases β i with
    | none => exact ((analyticAt_id.pow _).meromorphicAt).inv
    | some b => exact (analyticAt_const.add (analyticAt_id.pow _)).meromorphicAt
  refine h_meromorphic_on.congr (box_extension_bound.mono fun s hs => ?_)
  rw [Subsingleton.elim j 0]
  exact (hmaps s hs).2.symm

private lemma local_inversion_from_expansion {C : structure_with_polynomial_data Y 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y}
    {r ρ : ℝ} (hE : C.chart_parametrization_condition β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {x : Y} (hx : x ∈ C.Ω)
    (h_integrable_9 : ρ⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ) :
    ∃ i s, s ∈ punctured_disk (e i) r ∧ ‖s‖ ^ e i < ρ ∧ σ i s = x := by
  obtain ⟨hr, hroots, h_log_bound_14, hcover⟩ := hE
  have h_inv_self_eq_eval : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hρr
  obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := hcover x hx (h_integrable_9.imp (fun h => h_inv_self_eq_eval.trans_lt h)
    fun ⟨b, hb, h⟩ => ⟨b, hb, h.trans_le hρr⟩)
  dsimp only at hs hσ
  refine ⟨i, s, hs, ?_, hσ⟩
  obtain ⟨-, hβ, -, hmaps⟩ := h_log_bound_14 i
  have hp : C.p x 0 = branch_map (β i) (e i) s := hσ ▸ (hmaps s hs).2
  have hs0 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hsr : ‖s‖ ^ e i < r := hs.2
  cases main_hypothesis_chain_two_unconditional : β i with
  | none =>
    simp only [main_hypothesis_chain_two_unconditional, branch_map, Option.elim] at hp
    have hnorm : ‖C.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hp, norm_inv, norm_pow]
    rcases h_integrable_9 with h | ⟨b, hb, h⟩
    · rw [hnorm] at h
      exact (inv_lt_inv₀ hρ hs0).1 h
    · exfalso
      have h1 := norm_sub_norm_le (C.p x 0) b
      have h2 := (hroots b hb).1
      have h3 : r⁻¹ < (‖s‖ ^ e i)⁻¹ := (inv_lt_inv₀ hr hs0).2 hsr
      rw [hnorm] at h1
      linarith
  | some bi =>
    simp only [main_hypothesis_chain_two_unconditional, branch_map, Option.elim] at hp
    have bounded_integral_power_and_root := hβ bi main_hypothesis_chain_two_unconditional
    have hd : ‖C.p x 0 - bi‖ = ‖s‖ ^ e i := by rw [hp, add_sub_cancel_left, norm_pow]
    rcases h_integrable_9 with h | ⟨b, hb, h⟩
    · exfalso
      have h1 := norm_sub_norm_le (C.p x 0) bi
      have h2 := (hroots bi bounded_integral_power_and_root).1
      linarith
    · by_cases h_place_height_2 : b = bi
      · subst h_place_height_2
        rw [← hd]
        exact h
      · exfalso
        have h1 := (hroots bi bounded_integral_power_and_root).2 b hb h_place_height_2
        have h2 : ‖b - bi‖ ≤ ‖C.p x 0 - bi‖ + ‖C.p x 0 - b‖ := by
          calc ‖b - bi‖ = ‖(C.p x 0 - bi) - (C.p x 0 - b)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith

private lemma bounded_continuous_on_compact_fiber {n : ℕ} {U : structure_with_polynomial_data Y n} (hS : covering_basic_properties) (hU : U.valid_branch_chart) {F : Y → ℝ}
    (hF : ContinuousOn F U.Ω) {K : Set (lifting_data_valuation_ring_axioms n)} (hK : IsCompact K) (h_q_y_k_zero : ∀ ξ ∈ K, MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ M, ∀ x ∈ U.Ω, U.p x ∈ K → |F x| ≤ M := by
  refine hK.induction_on (p := fun S => ∃ M, ∀ x ∈ U.Ω, U.p x ∈ S → |F x| ≤ M) ⟨0, fun _ _ h => h.elim⟩
    (fun s t hst ⟨M, hM⟩ => ⟨M, fun x hx h => hM x hx (hst h)⟩)
    (fun s t ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun x hx h => h.elim (fun h => (hM x hx h).trans (le_max_left _ _))
      fun h => (hN x hx h).trans (le_max_right _ _)⟩) fun ξ hξ => ?_
  have hopen : IsOpen {ζ : lifting_data_valuation_ring_axioms n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen ξ (h_q_y_k_zero ξ hξ)
  obtain ⟨-, -, h_lintegral_tsum, -⟩ := hS n Y U hU
  obtain ⟨τ, hτ, hbij⟩ := h_lintegral_tsum (Metric.ball ξ ε) Metric.isOpen_ball (convex_ball ξ ε) fun ζ hζ => hball hζ
  have hsub : Metric.closedBall ξ (ε / 2) ⊆ Metric.ball ξ ε := Metric.closedBall_subset_ball (by linarith)
  have hbound : ∀ j, ∃ C, ∀ ζ ∈ Metric.closedBall ξ (ε / 2), ‖F (τ j ζ)‖ ≤ C := fun j =>
    (isCompact_closedBall ξ (ε / 2)).exists_bound_of_continuousOn
      ((hF.comp (hτ j).2.1 fun ζ hζ => ((hτ j).2.2 ζ hζ).1).mono hsub)
  choose C hC using hbound
  refine ⟨Metric.ball ξ (ε / 2), nhdsWithin_le_nhds (Metric.ball_mem_nhds ξ (by linarith)), ∑ j, |C j|,
    fun x hx hpx => ?_⟩
  obtain ⟨j, -, hj⟩ := (hbij (U.p x) (hsub (Metric.ball_subset_closedBall hpx))).surjOn ⟨hx, rfl⟩
  dsimp only at hj
  have := hC j (U.p x) (Metric.ball_subset_closedBall hpx)
  rw [hj, Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ j)))

private lemma local_boundedness_implies_global_bound {C : structure_with_polynomial_data Y 1} (hS : covering_basic_properties) (hC : C.valid_branch_chart) {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hE : C.chart_parametrization_condition β e σ r) {F : Y → ℝ} (hF : ContinuousOn F C.Ω)
    (multi_index_state_construction : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |F (σ i s)| ≤ c) : ∃ M, ∀ x ∈ C.Ω, |F x| ≤ M := by
  choose c hc using multi_index_state_construction
  obtain ⟨δ, hδ, box_extension_bound⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (eventually_all.2 hc))
  set δ' := min δ 1 with h_delta_prime_bound
  have delta_nonneg : 0 < δ' := lt_min hδ one_pos
  set ρ := min r (δ' ^ ∑ i, e i) with h_rho_def_3
  have hρ : 0 < ρ := lt_min hE.1 (pow_pos delta_nonneg _)
  have hρr : ρ ≤ r := min_le_left _ _
  let K : Set (lifting_data_valuation_ring_axioms 1) := {ξ | ‖ξ 0‖ ≤ ρ⁻¹ ∧ ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hK' : K = {ξ : lifting_data_valuation_ring_axioms 1 | ‖ξ 0‖ ≤ ρ⁻¹} ∩
          ⋂ b : ℂ, ⋂ (_ : MvPolynomial.eval (fun _ => b) C.Δ = 0), {ξ : lifting_data_valuation_ring_axioms 1 | ρ ≤ ‖ξ 0 - b‖} := by
        ext ξ
        simp only [K, mem_inter_iff, mem_iInter]
        rfl
      rw [hK']
      exact (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
        (isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_le continuous_const
          (continuous_norm.comp ((continuous_apply 0).sub continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : lifting_data_valuation_ring_axioms 1)) (r := ρ⁻¹)).subset fun ξ hξ => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (inv_nonneg.2 hρ.le)]
      intro j
      rw [Subsingleton.elim j 0]
      exact hξ.1
  have h_q_y_k_zero : ∀ ξ ∈ K, MvPolynomial.eval ξ C.Δ ≠ 0 := by
    intro ξ hξ h
    have neg_varpi_le_xi : ξ = fun _ => ξ 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [neg_varpi_le_xi] at h
    have := hξ.2 _ h
    simp only [sub_self, norm_zero] at this
    linarith
  obtain ⟨M, hM⟩ := bounded_continuous_on_compact_fiber hS hC hF hKc h_q_y_k_zero
  refine ⟨max M (∑ i, |c i|), fun x hx => ?_⟩
  by_cases hxK : C.p x ∈ K
  · exact (hM x hx hxK).trans (le_max_left _ _)
  · have h_integrable_9 : ρ⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ := by
      simp only [K, mem_ofPred_eq, not_and_or, not_le, not_forall, exists_prop] at hxK
      exact hxK
    obtain ⟨i, s, hs, h_lt_rho, rfl⟩ := local_inversion_from_expansion hE hρ hρr hx h_integrable_9
    have hsδ : ‖s‖ < δ' := by
      by_contra h
      replace h := not_lt.1 h
      have h1 : δ' ^ ∑ j, e j ≤ δ' ^ e i := pow_le_pow_of_le_one delta_nonneg.le (min_le_right _ _)
        (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
      have h2 : δ' ^ e i ≤ ‖s‖ ^ e i := pow_le_pow_left₀ delta_nonneg.le h _
      have h3 : ρ ≤ δ' ^ ∑ j, e j := min_le_right _ _
      linarith
    have := box_extension_bound (by rw [dist_zero_right]; exact hsδ.trans_le (min_le_left _ _)) hs.1 i
    exact this.trans ((le_abs_self _).trans
      ((Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)).trans (le_max_right _ _)))

theorem prop_triple_implication_holds : triple_implication_box_twist_to_chart_valuation := by
  intro f_is_additive curve_decomposition_on_zero_set n X Y _ _ U V ι A ψ θ hU hV hι is_unit_preserved_under_ring_map infimum_related_value hψ hθ h_siegel_exists h_rotation_invariant det_bound_divisibility h_kernel_nonzero_5
  obtain ⟨k, β, e, σ, r, hE⟩ := f_is_additive.two_element_finset Y V hV
  have pullback_pos_def_instance := curve_decomposition_on_zero_set n X U hU
  have hV' := pullback_pos_def_instance.2 1 Y V ι hV hι is_unit_preserved_under_ring_map infimum_related_value
  have h_continuous_9 : ContinuousOn (ψ ∘ ι) V.Ω :=
    ((f_is_additive.weakly_differentiable_of_norm_bounded 1 Y V hV).2.2.2.2.2.2.2.2 _ (hV'.2.2.2 ψ hψ)).1
  have multi_index_state_construction : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |(ψ ∘ ι) (σ i s)| ≤ c := by
    intro i
    have h_intro_b := chart_witnesses_global_property hE i
    have h_interp_cond : U.power_series_interpolation_condition (ι ∘ σ i) := hV'.1 _ h_intro_b
    obtain ⟨a, ha⟩ := (pullback_pos_def_instance.1 _ h_interp_cond).2.2 θ hθ
    obtain ⟨b, hb⟩ := (pullback_pos_def_instance.1 _ h_interp_cond).2.2 ψ hψ
    obtain ⟨C₀, hC₀⟩ := h_siegel_exists
    obtain ⟨C₁, hC₁⟩ := h_kernel_nonzero_5
    have ha0 : a = 0 := by
      refine bounded_composition_implies_log_coefficient_zero ha ⟨max C₁ C₀, h_intro_b.1.mono fun s hs => ?_⟩
      have h1 := hC₁ _ hs.2
      have h0 := hC₀ _ (is_unit_preserved_under_ring_map hs.2)
      simp only [Function.comp, Pi.zero_apply, zero_add] at h1 h0 ⊢
      rw [abs_le]
      constructor <;> [linarith [le_max_right C₁ C₀]; linarith [le_max_left C₁ C₀]]
    have hmono := (det_bound_divisibility _ a h_interp_cond ha).and (h_rotation_invariant _ b h_interp_cond hb)
    obtain ⟨g, hg1, hg⟩ := continuous_composition_yields_witness A (P := fun g => (g = 1 ↔ a = 0) ∧ A.has_linear_cocycle (-b) g)
      (h_interp_cond.1.mono fun _ h => h.1)
      (hmono.mono fun _ h γ hc hγ g hg => ⟨h.1 γ hc hγ g hg, h.2 γ hc hγ g hg⟩)
    obtain rfl := hg1.2 ha0
    have corollary_Q : b = 0 := by simpa using linear_cocycle_condition_forces_zero A hg
    subst corollary_Q
    obtain ⟨c, hc⟩ := hb
    exact ⟨c, hc.mono fun s hs => by simpa using hs⟩
  obtain ⟨M, hM⟩ := local_boundedness_implies_global_bound f_is_additive.lintegral_tsum_ite_eq_change_of_vars hV hE h_continuous_9 multi_index_state_construction
  exact ⟨⟨M, fun x hx => by simpa using (abs_le.1 (hM x hx)).2⟩,
    ⟨M, fun x hx => by have := (abs_le.1 (hM x hx)).1; simp only [Pi.zero_apply]; linarith⟩⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
