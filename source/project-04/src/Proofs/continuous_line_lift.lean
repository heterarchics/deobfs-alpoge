import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {n : ℕ}

private lemma line_slice_open_convex {O : Set (complex_vector_main_multivariable_approximation n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (a v : complex_vector_main_multivariable_approximation n) : IsOpen {l : ℂ | a + l • v ∈ O} ∧ Convex ℝ {l : ℂ | a + l • v ∈ O} := by
  refine ⟨hO.preimage (by fun_prop), ?_⟩
  have h_linear_map_3 : IsLinearMap ℝ fun l : ℂ => l • v :=
    ⟨fun l m => add_smul l m v, fun c l => smul_assoc c l v⟩
  exact (hc.translate_preimage_right a).is_linear_preimage h_linear_map_3

private lemma nonvanishing_eventually_on_line {O : Set (complex_vector_main_multivariable_approximation n)} {h : complex_vector_main_multivariable_approximation n → ℂ} (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) {a v : complex_vector_main_multivariable_approximation n} (ha : a ∈ O) (ha0 : h a ≠ 0)
    {l : ℂ} (hl : a + l • v ∈ O) : ∀ᶠ w in 𝓝[≠] l, h (a + w • v) ≠ 0 := by
  obtain ⟨h_covering_condition, hLc⟩ := line_slice_open_convex hO hc a v
  set L := {l : ℂ | a + l • v ∈ O}
  have hd : DifferentiableOn ℂ (fun l : ℂ => h (a + l • v)) L :=
    hh.comp (by fun_prop) (fun l hl => hl)
  have han := hd.analyticOnNhd h_covering_condition
  rcases (han l hl).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hLc.isPreconnected hl h0
      (show (0 : ℂ) ∈ L by simpa [L] using ha)
    exact absurd (by simpa using this) ha0
  · exact h0

private lemma tendsto_add_nhds_ne (l : ℂ) : Tendsto (fun s : ℂ => l + s) (𝓝[≠] 0) (𝓝[≠] l) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto' 0 l (add_zero l)).mono_left
      nhdsWithin_le_nhds
  · simpa using hs

private lemma lift_along_line (hPL : continuous_lift_convex_open) {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Group G] [MulAction G Z] {π : Z → X} {x : complex_vector_main_multivariable_approximation n → X} {O : Set (complex_vector_main_multivariable_approximation n)} {h : complex_vector_main_multivariable_approximation n → ℂ}
    (hπ : Order.covering_group_action G π univ) (hO : IsOpen O) (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O)
    (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (h_deriv_bound_8 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      monodromy_group_property G π (fun s => x (ζ + s • v)) (· = 1))
    {a : complex_vector_main_multivariable_approximation n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) (b : complex_vector_main_multivariable_approximation n) {z : Z} (hz : π z = x a) :
    IsPreconnected {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧
      ∃ τ : ℂ → Z, ContinuousOn τ {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧ τ 0 = z ∧
        (∀ s, π (τ s) = x (a + s • (b - a))) ∧ (b = a → τ 1 = z) := by
  obtain ⟨h_covering_condition, hLc⟩ := line_slice_open_convex hO hc a (b - a)
  have key := hPL X Z G π (fun l => x (a + l • (b - a))) {l : ℂ | a + l • (b - a) ∈ O}
    {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} hπ h_covering_condition hLc (fun l hl => hl.1)
    (fun l hl => by
      filter_upwards [nonvanishing_eventually_on_line hO hc hh ha.1 ha.2 hl,
        eventually_nhdsWithin_of_eventually_nhds (h_covering_condition.mem_nhds hl)] with w hw h_w_bound
      exact ⟨h_w_bound, hw⟩)
    (hx.comp (by fun_prop) (fun l hl => hl))
    (fun l hl => by
      have aeval_height_bound_height_valuation_bounds := (tendsto_add_nhds_ne l).eventually
        (nonvanishing_eventually_on_line hO hc hh ha.1 ha.2 (v := b - a) hl.1)
      have heq : ∀ s : ℂ, a + (l + s) • (b - a) = (a + l • (b - a)) + s • (b - a) := fun s => by
        rw [add_smul, add_assoc]
      simp only [heq] at aeval_height_bound_height_valuation_bounds ⊢
      exact h_deriv_bound_8 _ hl.1 _ aeval_height_bound_height_valuation_bounds)
  refine ⟨key.1, ?_⟩
  by_cases hba : b = a
  · subst hba
    exact ⟨fun _ => z, continuousOn_const, rfl, fun s => by simpa using hz, fun _ => rfl⟩
  · obtain ⟨τ, h_scaling_factor, g_nonzero_tau, h_tau_prop⟩ := key.2 0 z (by simpa using hz)
    exact ⟨τ, h_scaling_factor, g_nonzero_tau, h_tau_prop, fun h' => absurd h' hba⟩

private lemma lift_on_open_convex (hPL : continuous_lift_convex_open) (h_norm_bound_5 : homotopy_endpoint_continuity) {X Z G : Type} [TopologicalSpace X]
    [TopologicalSpace Z] [Group G] [MulAction G Z] {π : Z → X} {x : complex_vector_main_multivariable_approximation n → X}
    {O : Set (complex_vector_main_multivariable_approximation n)} {h : complex_vector_main_multivariable_approximation n → ℂ} (hπ : Order.covering_group_action G π univ) (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (h_deriv_bound_8 : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      monodromy_group_property G π (fun s => x (ζ + s • v)) (· = 1))
    {a : complex_vector_main_multivariable_approximation n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) {z : Z} (hz : π z = x a) :
    ∃ τ : complex_vector_main_multivariable_approximation n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ a = z ∧ ∀ ξ, π (τ ξ) = x ξ := by
  classical
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hSo : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  choose tau_map h_scaling_factor g_nonzero_tau h_tau_prop comm_cond using fun p : S => (lift_along_line hPL hπ hO hc hh hx h_deriv_bound_8 ha p hz).2
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2 hπ.covering
  have has_deriv_at_smul_single : Continuous fun q : S × ℂ => a + q.2 • ((q.1 : complex_vector_main_multivariable_approximation n) - a) := by fun_prop
  have hcont : Continuous fun p : S => tau_map p 1 := by
    refine h_norm_bound_5 S X Z π {q : S × ℂ | a + q.2 • ((q.1 : complex_vector_main_multivariable_approximation n) - a) ∈ S} (fun q => tau_map q.1 q.2) hcov
      (hSo.preimage has_deriv_at_smul_single) ?_ (fun p => ⟨by simpa using ha, by simp,
        (lift_along_line hPL hπ hO hc hh hx h_deriv_bound_8 ha p hz).1, h_scaling_factor p⟩)
      (continuous_const.congr fun p => (g_nonzero_tau p).symm)
    exact (hx.comp has_deriv_at_smul_single.continuousOn fun q hq => hq).congr fun q _ => h_tau_prop q.1 q.2
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨fun ξ => if hξ : ξ ∈ S then tau_map ⟨ξ, hξ⟩ 1 else (hsurj ξ).choose, ?_, ?_, fun ξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun p => ?_
    simp [p.2]
  · simp [ha, comm_cond ⟨a, ha⟩ rfl]
  · by_cases hξ : ξ ∈ S
    · simpa [hξ] using h_tau_prop ⟨ξ, hξ⟩ 1
    · simpa [hξ] using (hsurj ξ).choose_spec

theorem continuous_lift_multidisk_convexity : prop_implication_c_monodromy_covering_lifts := by
  intro hPL h_norm_bound_5 n X Z G _ _ _ _ π x O h hπ hO hc hh hx h_deriv_bound_8
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨?_, fun ζ z hz => ?_⟩
  · rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · rw [hS]
      exact isPreconnected_empty
    · refine isPreconnected_of_forall a fun p hp => ⟨(fun l : ℂ => a + l • (p - a)) ''
        {l : ℂ | a + l • (p - a) ∈ S}, ?_, ⟨0, by simpa using ha, by simp⟩,
        ⟨1, by simpa using hp, by simp⟩, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        exact hl
      · exact (lift_along_line hPL hπ hO hc hh hx h_deriv_bound_8 ha p (hsurj a).choose_spec).1.image _
          (by fun_prop)
  by_cases hζ : ζ ∈ S
  · exact lift_on_open_convex hPL h_norm_bound_5 hπ hO hc hh hx h_deriv_bound_8 hζ hz
  have h_tau0_nonneg : ∃ τ₀ : complex_vector_main_multivariable_approximation n → Z, ContinuousOn τ₀ S ∧ ∀ ξ, π (τ₀ ξ) = x ξ := by
    rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · exact ⟨fun ξ => (hsurj ξ).choose, by rw [hS]; exact continuousOn_empty _,
        fun ξ => (hsurj ξ).choose_spec⟩
    · obtain ⟨τ, h_scaling_factor, -, h_tau_prop⟩ := lift_on_open_convex hPL h_norm_bound_5 hπ hO hc hh hx h_deriv_bound_8 ha (hsurj a).choose_spec
      exact ⟨τ, h_scaling_factor, h_tau_prop⟩
  obtain ⟨τ₀, h_scaling_factor, h_tau_prop⟩ := h_tau0_nonneg
  refine ⟨Function.update τ₀ ζ z, h_scaling_factor.congr fun ξ hξ => ?_, by simp, fun ξ => ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hζ hξ)]
  · by_cases hξ : ξ = ζ
    · subst hξ
      simpa using hz
    · rw [Function.update_of_ne hξ]
      exact h_tau_prop ξ

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
