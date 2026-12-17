import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.analytic_root_selection_2

variable {k d : ℕ}

theorem root_continuous_selection (hP : gram_and_fibre_conditions) (hk : 0 < k) (u : integral_data k d) {T₀ y₀ : ℂ}
    (hs : (u.F T₀).Separable) (hr : (u.F T₀).IsRoot y₀) :
    ∃ g : ℂ → ℂ, ∃ ε > 0, ContinuousOn g (ball T₀ ε) ∧ g T₀ = y₀ ∧
      (∀ T ∈ ball T₀ ε, (u.F T).IsRoot (g T)) ∧
      ∀ᶠ z in 𝓝 (T₀, y₀), (u.F z.1).IsRoot z.2 → z.2 = g z.1 := by
  classical
  obtain ⟨hcov, -⟩ := hP k d hk
  obtain ⟨hdisc, U, hxU, hU, hpU, H, hH⟩ := hcov (u, T₀) hs
  let e₀ : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u, T₀), y₀), hr⟩
  have he₀ : e₀ ∈ (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U := hxU
  set i₁ := (H ⟨e₀, he₀⟩).2 with hi₁
  set V : Set ℂ := {T | (u, T) ∈ U} with h_v_def
  have hV : IsOpen V := hU.preimage (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨ε, hε, h_ball_subset_2⟩ := Metric.isOpen_iff.mp hV T₀ hxU
  let sec : ℂ → {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := fun T =>
    if hT : (u, T) ∈ U then (H.symm (⟨(u, T), hT⟩, i₁)).1 else e₀
  have cone_witt_cond : ∀ T (hT : (u, T) ∈ U), sec T = (H.symm (⟨(u, T), hT⟩, i₁)).1 := fun T hT => by simp [sec, hT]
  have h_sec_left_inv : ∀ T, (u, T) ∈ U → (sec T).1.1 = (u, T) := by
    intro T hT
    rw [cone_witt_cond T hT]
    have := hH (H.symm (⟨(u, T), hT⟩, i₁))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have h_sec_exists : H.symm (⟨(u, T₀), hxU⟩, i₁) = ⟨e₀, he₀⟩ := by
    apply H.injective
    rw [Homeomorph.apply_symm_apply]
    refine Prod.ext (Subtype.ext ?_) rfl
    exact (hH ⟨e₀, he₀⟩).symm
  refine ⟨fun T => (sec T).1.2, ε, hε, ?_, ?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun T => (sec T).1.2) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : V.domRestrict (fun T => (sec T).1.2) =
          fun T : V => ((H.symm (⟨(u, T.1), T.2⟩, i₁)).1).1.2 := by
        funext T
        simp only [Set.domRestrict_apply]
        rw [cone_witt_cond T.1 T.2]
      rw [this]
      fun_prop
    exact hc.mono h_ball_subset_2
  · show (sec T₀).1.2 = y₀
    rw [cone_witt_cond T₀ hxU, h_sec_exists]
  · intro T hT
    have h1 := (sec T).2
    rw [h_sec_left_inv T (h_ball_subset_2 hT)] at h1
    exact h1
  · set W : Set ((fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U) :=
      {e | (H e).2 = i₁} with h_weight_def
    have hW : IsOpen W := (isOpen_discrete {i₁}).preimage (continuous_snd.comp H.continuous)
    have hW' : IsOpen (Subtype.val '' W) := hpU.isOpenMap_subtype_val W hW
    obtain ⟨N, hN, h_cross_ratio⟩ := isOpen_induced_iff.mp hW'
    have h_e0_in_image : e₀ ∈ Subtype.val '' W := ⟨⟨e₀, he₀⟩, rfl, rfl⟩
    have hN₀ : ((u, T₀), y₀) ∈ N := by
      rw [← h_cross_ratio] at h_e0_in_image
      exact h_e0_in_image
    have hφ : Continuous fun z : ℂ × ℂ => ((u, z.1), z.2) := by fun_prop
    filter_upwards [hφ.continuousAt.preimage_mem_nhds (hN.mem_nhds hN₀)] with z hz bounded_integral_power_and_root
    have hz' : (⟨((u, z.1), z.2), bounded_integral_power_and_root⟩ : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2})
        ∈ Subtype.val '' W := by
      rw [← h_cross_ratio]
      exact hz
    obtain ⟨e', h_e_prime_3, coroot_commutes_with_other_e⟩ := hz'
    have hU' : (u, z.1) ∈ U := by
      have := e'.2
      simp only [Set.mem_preimage] at this
      rw [coroot_commutes_with_other_e] at this
      exact this
    have h_e_prime_eq : H e' = (⟨(u, z.1), hU'⟩, i₁) := by
      refine Prod.ext (Subtype.ext ?_) h_e_prime_3
      rw [hH e', coroot_commutes_with_other_e]
    have : sec z.1 = ⟨((u, z.1), z.2), bounded_integral_power_and_root⟩ := by
      rw [cone_witt_cond z.1 hU', ← h_e_prime_eq, Homeomorph.symm_apply_apply, coroot_commutes_with_other_e]
    show z.2 = (sec z.1).1.2
    rw [this]

theorem analytic_identity_principle_on_preconnected_set (hP : gram_and_fibre_conditions) (hk : 0 < k) (u : integral_data k d) {P : Set ℂ}
    (hPc : IsPreconnected P) (hreg : ∀ T ∈ P, (u.F T).Separable) {g₁ g₂ : ℂ → ℂ}
    (h₁ : ContinuousOn g₁ P) (h₂ : ContinuousOn g₂ P) (r₁ : ∀ T ∈ P, (u.F T).IsRoot (g₁ T))
    (r₂ : ∀ T ∈ P, (u.F T).IsRoot (g₂ T)) {T₀ : ℂ} (hT₀ : T₀ ∈ P) (he : g₁ T₀ = g₂ T₀) :
    EqOn g₁ g₂ P := by
  classical
  have key : ∀ T ∈ P, ∀ᶠ T' in 𝓝[P] T, (g₁ T' = g₂ T' ↔ g₁ T = g₂ T) := by
    intro T hT
    by_cases he : g₁ T = g₂ T
    · obtain ⟨g, ε, -, -, -, -, hg⟩ := root_continuous_selection hP hk u (hreg T hT) (r₁ T hT)
      have c₁ : Tendsto (fun T' => (T', g₁ T')) (𝓝[P] T) (𝓝 (T, g₁ T)) :=
        (continuousWithinAt_id.prodMk (h₁ T hT)).tendsto
      have c₂ : Tendsto (fun T' => (T', g₂ T')) (𝓝[P] T) (𝓝 (T, g₁ T)) := by
        rw [he]
        exact (continuousWithinAt_id.prodMk (h₂ T hT)).tendsto
      filter_upwards [c₁.eventually hg, c₂.eventually hg, self_mem_nhdsWithin] with T' e₁ e₂ hT'
      simp only [he, iff_true]
      rw [e₁ (r₁ T' hT'), e₂ (r₂ T' hT')]
    · have kernel_nonzero : ∀ᶠ T' in 𝓝[P] T, g₁ T' ≠ g₂ T' :=
        ((h₁ T hT).prodMk (h₂ T hT)).tendsto.eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)
      filter_upwards [kernel_nonzero] with T' hT'
      simp only [hT', he]
  have hf : ContinuousOn (fun T => decide (g₁ T = g₂ T)) P := by
    intro T hT
    unfold ContinuousWithinAt
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [key T hT] with T' hT'
    exact decide_eq_decide.mpr hT'
  intro T hT
  have := hPc.constant hf hT hT₀
  simpa [he] using this

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.analytic_root_selection_2
