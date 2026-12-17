import Proofs.box_twist_implication_chain
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Set Filter Topology Metric
open scoped Convex

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open _root_.bounded_height_framework.height_bound_conjectures_2.Order

private theorem complex_line_slope_formula {e d p : ℂ} {σ t u : ℝ} (hd : d ≠ 0) (hσ : σ ≠ 0)
    (hp : p = e + u * (d * (σ + t * Complex.I))) (hpe : p ≠ e) :
    t = σ * ((p - e) / d).im / ((p - e) / d).re := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hpe (by simpa using hp)
  have hw : (p - e) / d = ((u * σ : ℝ) : ℂ) + ((u * t : ℝ) : ℂ) * Complex.I := by
    rw [hp, div_eq_iff hd]
    push_cast
    ring
  rw [hw]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

private theorem open_convex_minus_countable_preconnected {U C : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hC : C.Countable) : IsPreconnected (U \ C) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  by_cases hab : a = b
  · subst hab
    exact ⟨{a}, singleton_subset_iff.2 ha, rfl, rfl, isPreconnected_singleton⟩
  have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  let polar_point_near_target : ℝ → ℂ := fun t => a + (b - a) * (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
  let slope : ℝ → ℂ → ℂ → ℝ := fun σ e p =>
    σ * ((p - e) / (b - a)).im / ((p - e) / (b - a)).re
  have ht_result : (slope (1 / 2) a '' C ∪ slope (-1 / 2) b '' C).Countable :=
    (hC.image _).union (hC.image _)
  have hopen : IsOpen {t : ℝ | polar_point_near_target t ∈ U} := hU.preimage (by fun_prop)
  have hmid : polar_point_near_target 0 ∈ U := by
    have : polar_point_near_target 0 = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
      simp only [polar_point_near_target, Complex.real_smul]
      push_cast
      ring
    rw [this]
    exact hconv ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t, htU, h_dense_compl⟩ := (ht_result.dense_compl ℝ).inter_open_nonempty _ hopen ⟨0, hmid⟩
  have h_witness_7 : ∀ (e : ℂ) (σ : ℝ), e ∈ U \ C → σ ≠ 0 → polar_point_near_target t - e = (b - a) * (σ + t * Complex.I) →
      t ∉ slope σ e '' C → [e -[ℝ] polar_point_near_target t] ⊆ U \ C := by
    intro e σ he hσ hdir hnot p hp
    refine ⟨hconv.segment_subset he.1 htU hp, fun h_map_algebra => hnot ⟨p, h_map_algebra, ?_⟩⟩
    rw [segment_eq_image'] at hp
    obtain ⟨u, -, rfl⟩ := hp
    refine (complex_line_slope_formula hd hσ (u := u) ?_ fun hpe => he.2 (by rwa [hpe] at h_map_algebra)).symm
    show e + u • (polar_point_near_target t - e) = _
    rw [Complex.real_smul, hdir]
  have hnot : t ∉ slope (1 / 2) a '' C ∧ t ∉ slope (-1 / 2) b '' C := by
    simpa only [mem_compl_iff, mem_union, not_or] using h_dense_compl
  refine ⟨[a -[ℝ] polar_point_near_target t] ∪ [b -[ℝ] polar_point_near_target t], union_subset ?_ ?_, Or.inl (left_mem_segment ℝ _ _),
    Or.inr (left_mem_segment ℝ _ _), IsPreconnected.union (polar_point_near_target t) (right_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
      (convex_segment _ _).isPreconnected⟩
  · exact h_witness_7 a _ ha (by norm_num) (by simp only [polar_point_near_target]; ring) hnot.1
  · refine h_witness_7 b _ hb (by norm_num) ?_ hnot.2
    simp only [polar_point_near_target]
    push_cast
    ring

private theorem isolated_points_implies_countable {D : Set ℂ}
    (hD : ∀ h ∈ D, ∀ᶠ w in 𝓝[≠] h, w ∉ D) : D.Countable := by
  have : DiscreteTopology D := by
    rw [discreteTopology_subtype_iff]
    intro h hh
    rw [← disjoint_iff, disjoint_principal_right]
    exact hD h hh
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

section Lift

variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  {π : Z → X}

private theorem preconnected_lift_uniqueness (hP : valid_polarization_structure G π univ) {S : Set ℂ} (hS : IsPreconnected S)
    {τ₁ τ₂ : ℂ → Z} (h₁ : ContinuousOn τ₁ S) (h₂ : ContinuousOn τ₂ S)
    (he : ∀ p ∈ S, π (τ₁ p) = π (τ₂ p)) : ∃ g : G, ∀ p ∈ S, g • τ₁ p = τ₂ p := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨1, fun p hp => hp.elim⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ₁ p₀) (τ₂ p₀) (mem_univ _) (he p₀ hp₀).symm
  refine ⟨g, fun p hp => hcov.eqOn_of_comp_eqOn hS ((hP.cont g).comp_continuousOn h₁) h₂
    (fun q hq => ?_) hp₀ hg hp⟩
  simp [hP.inv, he q hq]

private theorem local_lift_existence_monodromy_covering_lifts (local_lift_disk : local_lift_punctured_disk) (hP : valid_polarization_structure G π univ) {x : ℂ → X}
    {O W : Set ℂ} (hO : IsOpen O) (hdisc : ∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W)
    (hx : ContinuousOn x W) (h_deriv_bound_7 : ∀ h ∈ O \ W, monodromy_group_property G π (fun s => x (h + s)) (· = 1))
    {h : ℂ} (hh : h ∈ O) :
    ∃ ρ > (0 : ℝ), ball h ρ ⊆ O ∧ ball h ρ \ {h} ⊆ W ∧ ∃ τ : ℂ → Z,
      ContinuousOn τ (ball h ρ ∩ W) ∧ ∀ p ∈ ball h ρ ∩ W, π (τ p) = x p := by
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  obtain ⟨ε, hε, h_eps_in_o⟩ := Metric.isOpen_iff.mp hO h hh
  obtain ⟨δ, hδ, h_inner_sum_lt_dim⟩ := Metric.mem_nhdsWithin_iff.mp (hdisc h hh)
  by_cases h_log_height_eval : h ∈ W
  · have hball : ball h δ ⊆ W := fun p hp => by
      by_cases hph : p = h
      · exact hph ▸ h_log_height_eval
      · exact h_inner_sum_lt_dim ⟨hp, hph⟩
    obtain ⟨e, he⟩ := hP.surj (x h) (mem_univ _)
    obtain ⟨Φ, h_phi_prop, hΦ⟩ := hcov.isLocalHomeomorph e
    have hxh : ContinuousAt x h := hx.continuousAt (mem_of_superset (ball_mem_nhds h hδ) hball)
    have h_t_zero_beyond_m : x h ∈ Φ.target := by rw [← he, hΦ]; exact Φ.map_source h_phi_prop
    obtain ⟨κ, hκ, aeval_comp_eq⟩ := Metric.mem_nhds_iff.mp (hxh.preimage_mem_nhds (Φ.open_target.mem_nhds h_t_zero_beyond_m))
    refine ⟨min ε (min δ κ), lt_min hε (lt_min hδ hκ),
      (ball_subset_ball (min_le_left _ _)).trans h_eps_in_o, fun p hp => ?_, fun p => Φ.symm (x p), ?_, ?_⟩
    · exact hball (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp.1)
    · refine Φ.continuousOn_symm.comp (hx.mono inter_subset_right) fun p hp => ?_
      exact aeval_comp_eq (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp.1)
    · intro p hp
      rw [hΦ]
      exact Φ.right_inv (aeval_comp_eq (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp.1))
  · have hmaps : ∀ s ∈ ball (0 : ℂ) (min ε δ) \ {0}, h + s ∈ W := fun s hs => by
      refine h_inner_sum_lt_dim ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
        exact lt_of_lt_of_le hs.1 (min_le_right _ _)
      · simpa using hs.2
    obtain ⟨τ₀, h_9, h_tau_4⟩ := local_lift_disk X Z G π (fun s => x (h + s)) (min ε δ) hP
      (hx.comp (continuous_const.add continuous_id).continuousOn hmaps) (h_deriv_bound_7 h ⟨hh, h_log_height_eval⟩)
    have hsub : ∀ p ∈ ball h (min ε δ) ∩ W, p - h ∈ ball (0 : ℂ) (min ε δ) \ {0} := fun p hp => by
      refine ⟨by rw [mem_ball, dist_zero_right, ← dist_eq_norm]; exact hp.1, ?_⟩
      rw [mem_singleton_iff, sub_eq_zero]
      rintro rfl
      exact h_log_height_eval hp.2
    refine ⟨min ε δ, lt_min hε hδ, (ball_subset_ball (min_le_left _ _)).trans h_eps_in_o,
      fun p hp => h_inner_sum_lt_dim ⟨ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩, fun p => τ₀ (p - h), ?_, ?_⟩
    · exact h_9.comp (continuous_sub_right h).continuousOn hsub
    · intro p hp
      simpa using h_tau_4 (p - h)

private theorem local_ring_lift (hcc : covering_map_from_cocycle) (local_lift_disk : local_lift_punctured_disk) (hP : valid_polarization_structure G π univ)
    {x : ℂ → X} {O W : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O) (alg_map_in_oval : W ⊆ O)
    (hdisc : ∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) (hx : ContinuousOn x W)
    (h_deriv_bound_7 : ∀ h ∈ O \ W, monodromy_group_property G π (fun s => x (h + s)) (· = 1)) :
    ∃ T : ℂ → Z, ContinuousOn T W ∧ ∀ p ∈ W, π (T p) = x p := by
  classical
  rcases W.eq_empty_or_nonempty with hW | ⟨a₀, ha₀⟩
  · exact ⟨fun p => (hP.surj (x p) (mem_univ _)).choose, by simp [hW], by simp [hW]⟩
  have : Nonempty Z := ⟨(hP.surj (x a₀) (mem_univ _)).choose⟩
  choose! ρ hρ h_valuation_8 spectral_independence τ h_scaling_factor h_tau_prop using fun h (hh : h ∈ O) =>
    local_lift_existence_monodromy_covering_lifts local_lift_disk hP hO hdisc hx h_deriv_bound_7 hh
  have hconn : ∀ a ∈ O, ∀ b : ℂ, IsPreconnected (ball a (ρ a) ∩ ball b (ρ b) ∩ W) := by
    intro a ha b
    have hC : ((ball a (ρ a) ∩ ball b (ρ b)) \ W).Countable :=
      (countable_singleton a).mono fun p hp => by_contra fun hpa => hp.2 (spectral_independence a ha ⟨hp.1.1, hpa⟩)
    have := open_convex_minus_countable_preconnected (isOpen_ball.inter isOpen_ball)
      ((convex_ball a (ρ a)).inter (convex_ball b (ρ b))) hC
    rwa [sdiff_sdiff_right_self] at this
  have hK : ∀ a ∈ O, ∀ b ∈ O, ∃ g : G, ∀ p ∈ ball a (ρ a) ∩ ball b (ρ b) ∩ W, g • τ a p = τ b p :=
    fun a ha b hb => preconnected_lift_uniqueness hP (hconn a ha b)
      ((h_scaling_factor a ha).mono fun p hp => ⟨hp.1.1, hp.2⟩) ((h_scaling_factor b hb).mono fun p hp => ⟨hp.1.2, hp.2⟩)
      fun p hp => by rw [h_tau_prop a ha p ⟨hp.1.1, hp.2⟩, h_tau_prop b hb p ⟨hp.1.2, hp.2⟩]
  choose! K hKs using hK
  have huniq : ∀ (g g' : G) (e : Z), g • e = g' • e → g = g' := fun g g' e independent_on_Z =>
    (hP.trans e (g' • e) (mem_univ _) (hP.inv _ _)).unique independent_on_Z rfl
  have hmem : ∀ a ∈ O, ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ ball a (ρ a) → ∃ p ∈ V, p ∈ W :=
    fun a ha V hV kernel_nonzero main_result_instance_witt_vector_weight_filtration => by
      obtain ⟨p, hpV, hpa⟩ := (dense_compl_singleton a).inter_open_nonempty V hV kernel_nonzero
      exact ⟨p, hpV, spectral_independence a ha ⟨main_result_instance_witt_vector_weight_filtration hpV, hpa⟩⟩
  have h_bound_115 : cone_ring_condition (fun a b : O => K a b) := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · obtain ⟨p, hp, hpW⟩ := hmem a a.2 _ isOpen_ball (nonempty_ball.2 (hρ a a.2)) subset_rfl
      exact huniq _ 1 (τ a p) (by rw [one_smul]; exact hKs a a.2 a a.2 p ⟨⟨hp, hp⟩, hpW⟩)
    · have h1 : ∀ᶠ b : O in 𝓝 a, (b : ℂ) ∈ ball (a : ℂ) (ρ a) :=
        continuous_subtype_val.continuousAt.eventually
          (isOpen_ball.mem_nhds (mem_ball_self (hρ a a.2)))
      filter_upwards [h1] with b hb
      have h2 : ∀ᶠ c : O in 𝓝 b, (c : ℂ) ∈ ball (a : ℂ) (ρ a) ∩ ball (b : ℂ) (ρ b) :=
        continuous_subtype_val.continuousAt.eventually
          ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hb, mem_ball_self (hρ b b.2)⟩)
      filter_upwards [h2] with c hc
      obtain ⟨p, hp, hpW⟩ := hmem a a.2 _ ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
        ⟨c, hc, mem_ball_self (hρ c c.2)⟩ fun q hq => hq.1.1
      have h_valuation_roth := hKs a a.2 b b.2 p ⟨⟨hp.1.1, hp.1.2⟩, hpW⟩
      have h_nonsingular_2 := hKs b b.2 c c.2 p ⟨⟨hp.1.2, hp.2⟩, hpW⟩
      have hks_apply := hKs a a.2 c c.2 p ⟨⟨hp.1.1, hp.2⟩, hpW⟩
      exact huniq _ _ (τ a p) (by rw [hks_apply, mul_smul, h_valuation_roth, h_nonsingular_2])
  obtain ⟨t, ht, hnhds⟩ := hcc O G G (fun a b : O => K a b) h_bound_115
  let := t
  have h_applied_7 := alg_map_in_oval ha₀
  have : SimplyConnectedSpace O := by
    have := hconv.contractibleSpace ⟨a₀, h_applied_7⟩
    infer_instance
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    ht.existsUnique_continuousMap_lifts (ContinuousMap.id O) ⟨a₀, h_applied_7⟩ (⟨a₀, h_applied_7⟩, 1) rfl
  have h_norm_bound_3 : ∀ b, (F b).1 = b := fun b => congrFun hF b
  have hs : ∀ a : O, ∀ᶠ b in 𝓝 a, (F b).2 = K a b * (F a).2 := by
    intro a
    have hFa : F a = (a, (F a).2) := Prod.ext (h_norm_bound_3 a) rfl
    have hcont := F.continuous.continuousAt (x := a)
    rw [ContinuousAt, hFa, hnhds] at hcont
    filter_upwards [hcont range_mem_map] with b hb
    obtain ⟨b', hb'⟩ := hb
    have h1 : b' = b := by simpa [h_norm_bound_3] using congrArg Prod.fst hb'
    subst h1
    simpa [smul_eq_mul] using (congrArg Prod.snd hb').symm
  let T : ℂ → Z := fun p => if hp : p ∈ O then ((F ⟨p, hp⟩).2)⁻¹ • τ p p else τ p p
  have hloc : ∀ h (hh : h ∈ O), ∀ᶠ p in 𝓝 h, p ∈ W → T p = ((F ⟨h, hh⟩).2)⁻¹ • τ h p := by
    intro h hh
    have h1 := hs ⟨h, hh⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [h1, isOpen_ball.mem_nhds (mem_ball_self (hρ h hh))] with p hp hpb hpW
    have w_pow_in_ring := alg_map_in_oval hpW
    have e1 := hp ⟨p, w_pow_in_ring⟩ rfl
    have e2 := hKs h hh p w_pow_in_ring p ⟨⟨hpb, mem_ball_self (hρ p w_pow_in_ring)⟩, hpW⟩
    simp only [T, w_pow_in_ring, ↓reduceDIte]
    rw [e1, ← e2, mul_inv_rev, mul_smul, inv_smul_smul]
  refine ⟨T, fun h h_log_height_eval => ?_, fun p hp => ?_⟩
  · have hh := alg_map_in_oval h_log_height_eval
    have h_cont_within : ContinuousWithinAt (τ h) W h :=
      (h_scaling_factor h hh h ⟨mem_ball_self (hρ h hh), h_log_height_eval⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds h (hρ h hh))) self_mem_nhdsWithin)
    have hc : ContinuousWithinAt (fun p => ((F ⟨h, hh⟩).2)⁻¹ • τ h p) W h :=
      (hP.cont _).continuousAt.comp_continuousWithinAt h_cont_within
    refine hc.congr_of_eventuallyEq ?_ ((hloc h hh).self_of_nhds h_log_height_eval)
    filter_upwards [nhdsWithin_le_nhds (hloc h hh), self_mem_nhdsWithin] with p hp hpW using hp hpW
  · simp [T, alg_map_in_oval hp, hP.inv, h_tau_prop p (alg_map_in_oval hp) p ⟨mem_ball_self (hρ p (alg_map_in_oval hp)), hp⟩]

end Lift

theorem main_result_79 : prop_implication_b_monodromy_covering_lifts := by
  classical
  intro hcc local_lift_disk X Z G _ _ _ _ π x O W hP hO hconv alg_map_in_oval hdisc hx h_deriv_bound_7
  refine ⟨?_, fun w z hz => ?_⟩
  · have hD : (O \ W).Countable := isolated_points_implies_countable fun h hh =>
      (hdisc h hh.1).mono fun w hw h_witness_93 => h_witness_93.2 hw
    have := open_convex_minus_countable_preconnected hO hconv hD
    rwa [sdiff_sdiff_cancel_left alg_map_in_oval] at this
  obtain ⟨T, h_continuous_4, h_c_in_pi_a⟩ := local_ring_lift hcc local_lift_disk hP hO hconv alg_map_in_oval hdisc hx h_deriv_bound_7
  have pick : ∀ s, ∃ e, π e = x s := fun s => hP.surj (x s) (mem_univ _)
  obtain ⟨g, hg⟩ : ∃ g : G, w ∈ W → g • T w = z := by
    by_cases hw : w ∈ W
    · obtain ⟨g, hg, -⟩ := hP.trans (T w) z (mem_univ _) (by rw [hz, h_c_in_pi_a w hw])
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hw⟩
  refine ⟨fun s => if s ∈ W then g • T s else if s = w then z else (pick s).choose, ?_, ?_, ?_⟩
  · refine ((hP.cont g).comp_continuousOn h_continuous_4).congr fun s hs => ?_
    simp [hs]
  · by_cases hw : w ∈ W
    · simp [hw, hg hw]
    · simp [hw]
  · intro s
    by_cases hs : s ∈ W
    · simp [hs, hP.inv, h_c_in_pi_a s hs]
    · by_cases theta_series_eq : s = w
      · subst theta_series_eq; simp [hs, hz]
      · simp [hs, theta_series_eq, (pick s).choose_spec]

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
