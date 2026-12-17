import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Polynomial unitInterval

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

variable {k d : ℕ}

private lemma continuous_pair_to_complex : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.congr fun p => by
    apply Complex.ext <;> simp

private lemma root_set_implies_is_root {p : ℂ[X]} {z : ℂ} (h : z ∈ p.rootSet ℂ) : p.IsRoot z := by
  rw [mem_rootSet] at h
  simpa using h.2

private lemma root_uniqueness_on_connected
    (hcov : IsCoveringMapOn (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable})
    {A : Type} [TopologicalSpace A] [PreconnectedSpace A] (β : A → integral_data k d × ℂ) (hβ : Continuous β)
    (hsep : ∀ x, ((β x).1.F (β x).2).Separable) (φ ψ : A → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (h_is_root_2 : ∀ x, ((β x).1.F (β x).2).IsRoot (φ x)) (h_is_root : ∀ x, ((β x).1.F (β x).2).IsRoot (ψ x))
    (x₀ : A) (h₀ : φ x₀ = ψ x₀) : φ = ψ := by
  have block_to_move_alt := hcov.isCoveringMap_restrictPreimage
  let G₁ : A → (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹'
      {w | (w.1.F w.2).Separable} := fun x => ⟨⟨(β x, φ x), h_is_root_2 x⟩, hsep x⟩
  let G₂ : A → (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹'
      {w | (w.1.F w.2).Separable} := fun x => ⟨⟨(β x, ψ x), h_is_root x⟩, hsep x⟩
  have hG₁ : Continuous G₁ := ((hβ.prodMk hφ).subtype_mk _).subtype_mk _
  have hG₂ : Continuous G₂ := ((hβ.prodMk hψ).subtype_mk _).subtype_mk _
  have hG : G₁ = G₂ := block_to_move_alt.eq_of_comp_eq hG₁ hG₂ (funext fun x => rfl) x₀ (by simp [G₁, G₂, h₀])
  funext x
  exact congrArg (fun z => z.1.1.2) (congrFun hG x)

private lemma root_path_lifting_existence
    (hcov : IsCoveringMapOn (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable})
    {A : Type} [TopologicalSpace A] (β : I × A → integral_data k d × ℂ) (hβ : Continuous β)
    (hsep : ∀ x, ((β x).1.F (β x).2).Separable) (f : A → ℂ) (hf : Continuous f)
    (hr : ∀ a, ((β (0, a)).1.F (β (0, a)).2).IsRoot (f a)) :
    ∃ G : I × A → ℂ, Continuous G ∧ (∀ x, ((β x).1.F (β x).2).IsRoot (G x)) ∧ ∀ a, G (0, a) = f a := by
  have block_to_move_alt := hcov.isCoveringMap_restrictPreimage
  let H : C(I × A, {w : integral_data k d × ℂ | (w.1.F w.2).Separable}) := ⟨fun x => ⟨β x, hsep x⟩, hβ.subtype_mk _⟩
  let F₀ : C(A, (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹'
      {w | (w.1.F w.2).Separable}) :=
    ⟨fun a => ⟨⟨(β (0, a), f a), hr a⟩, hsep _⟩,
      (((hβ.comp (continuous_const.prodMk continuous_id)).prodMk hf).subtype_mk _).subtype_mk _⟩
  let L := block_to_move_alt.liftHomotopy H F₀ (fun a => rfl)
  refine ⟨fun x => (L x).1.1.2, continuous_snd.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp L.continuous)), fun x => ?_, fun a => ?_⟩
  · have hx : (L x).1.1.1 = β x :=
      congrArg Subtype.val (congrFun (block_to_move_alt.liftHomotopy_lifts H F₀ (fun a => rfl)) x)
    have r := (L x).1.2
    rw [hx] at r
    exact r
  · show (L (0, a)).1.1.2 = f a
    rw [block_to_move_alt.liftHomotopy_zero H F₀ (fun a => rfl) a]
    rfl

private lemma frame_monodromy_endpoint
    (hcov : IsCoveringMapOn (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable})
    (S : Frame k d) {u : integral_data k d} {a b h : ℝ} (hA : ext_is_good u a b h) (j : Fin k) (φ : I → ℂ)
    (hφ : Continuous φ) (hr : ∀ s : I, (u.F ⟨a + s * (b - a), h⟩).IsRoot (φ s))
    (h₀ : φ 0 = S.Y j (u, a, h)) : φ 1 = S.Y (S.M u a b h j) (u, b, h) := by
  obtain ⟨η, h_coeff_eq_8, norm_eq_3, h_eta_prop, h_weight_bounded⟩ := S.cross u a b h j hA
  have hmem : ∀ s : I, a + s * (b - a) ∈ Icc a b := fun s =>
    ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hA.1)), by nlinarith [s.2.2, hA.1]⟩
  have hcont : Continuous fun s : I => a + (s : ℝ) * (b - a) :=
    continuous_const.add (continuous_subtype_val.mul continuous_const)
  have hβ : Continuous fun s : I => (u, (⟨a + s * (b - a), h⟩ : ℂ)) :=
    continuous_const.prodMk (continuous_pair_to_complex.comp (hcont.prodMk continuous_const))
  have heq := root_uniqueness_on_connected hcov (fun s : I => (u, (⟨a + s * (b - a), h⟩ : ℂ))) hβ
    (fun s => hA.2.2 _ (hmem s)) φ (fun s => η (a + s * (b - a))) hφ
    (h_coeff_eq_8.comp_continuous hcont hmem) hr (fun s => norm_eq_3 _ (hmem s)) 0 (by simp [h₀, h_eta_prop])
  rw [congrFun heq 1]
  simp [h_weight_bounded]

private lemma frame_monodromy_locally_constant
    (hcov : IsCoveringMapOn (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable})
    (S : Frame k d) {A : Type} [TopologicalSpace A] (U : A → integral_data k d) (H : A → ℝ)
    (hU : Continuous U) (hH : Continuous H) {a b : ℝ} (hA : ∀ x, ext_is_good (U x) a b (H x)) (j : Fin k)
    (x₀ : A) : ∀ᶠ x in 𝓝 x₀, S.M (U x) a b (H x) j = S.M (U x₀) a b (H x₀) j := by
  have has_deriv_at_smul_single : ∀ (c : ℝ), (∀ x, ∀ t, is_wth_power_form (U x) c t) → ∀ i, Continuous fun x => S.Y i (U x, c, H x) :=
    fun c hc i => continuous_iff_continuousAt.2 fun x =>
      ((S.line (U x) c (H x) (hc x)).2.1 i).comp (f := fun x => (U x, c, H x))
        (hU.continuousAt.prodMk (continuousAt_const.prodMk hH.continuousAt))
  have hla : ∀ x, ∀ t, is_wth_power_form (U x) a t := fun x t => ((hA x).2.1 t).1
  have hlb : ∀ x, ∀ t, is_wth_power_form (U x) b t := fun x t => ((hA x).2.1 t).2
  have hmem : ∀ s : I, a + s * (b - a) ∈ Icc a b := fun s =>
    ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 (hA x₀).1)), by nlinarith [s.2.2, (hA x₀).1]⟩
  let β : I × A → integral_data k d × ℂ := fun p => (U p.2, ⟨a + p.1 * (b - a), H p.2⟩)
  have hβ : Continuous β := (hU.comp continuous_snd).prodMk (continuous_pair_to_complex.comp
    ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
      (hH.comp continuous_snd)))
  obtain ⟨G, h_continuous_on_4, h_extra_79, hG₀⟩ := root_path_lifting_existence hcov β hβ (fun p => (hA p.2).2.2 _ (hmem p.1))
    (fun x => S.Y j (U x, a, H x)) (has_deriv_at_smul_single a hla j) (fun x => by
      have := root_set_implies_is_root ((S.line (U x) a (H x) (hla x)).1.mapsTo (mem_univ j))
      simpa [β] using this)
  have multi_index_state_construction : ∀ x, G (1, x) = S.Y (S.M (U x) a b (H x) j) (U x, b, H x) := fun x =>
    frame_monodromy_endpoint hcov S (hA x) j (fun s => G (s, x)) (h_continuous_on_4.comp (continuous_id.prodMk continuous_const))
      (fun s => h_extra_79 (s, x)) (hG₀ x)
  have hg : ContinuousAt (fun x => G (1, x)) x₀ :=
    (h_continuous_on_4.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hinj : Function.Injective fun i => S.Y i (U x₀, b, H x₀) := fun i i' e =>
    (S.line (U x₀) b (H x₀) (hlb x₀)).1.injOn (mem_univ i) (mem_univ i') e
  have kernel_nonzero : ∀ᶠ x in 𝓝 x₀, ∀ i, i ≠ S.M (U x₀) a b (H x₀) j →
      S.Y i (U x, b, H x) - G (1, x) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i = S.M (U x₀) a b (H x₀) j
    · exact Filter.Eventually.of_forall fun x h => absurd hi h
    · have h0 : S.Y i (U x₀, b, H x₀) - G (1, x₀) ≠ 0 := by
        rw [multi_index_state_construction, sub_ne_zero]
        exact fun e => hi (hinj e)
      filter_upwards [((has_deriv_at_smul_single b hlb i).continuousAt.sub hg).eventually_ne h0] with x hx _ using hx
  filter_upwards [kernel_nonzero] with x hx
  by_contra hc
  exact hx _ hc (by rw [multi_index_state_construction, sub_self])

theorem main_result_33 : covering_analyticity_imply_frame_multiplicativity_continuity := by
  intro hPL k d S u a b h hk hA
  have hcov := (hPL k d hk).1
  have hopen := (hPL k d hk).2.1
  refine ⟨fun c hB => ?_, fun h' hh' hR => ?_, ?_⟩
  · have hC : ext_is_good u a c h := ⟨hA.1.trans hB.1, fun t => ⟨(hA.2.1 t).1, (hB.2.1 t).2⟩, fun x hx =>
      if hxb : x ≤ b then hA.2.2 x ⟨hx.1, hxb⟩ else hB.2.2 x ⟨(not_le.1 hxb).le, hx.2⟩⟩
    refine Equiv.ext fun j => ?_
    rw [Equiv.Perm.mul_apply]
    obtain ⟨η, h_coeff_eq_8, norm_eq_3, h_eta_prop, h_cross_result_2⟩ := S.cross u a c h j hC
    obtain ⟨η₁, cross_bound, h_cross_prop, h_eta_le_half, eta_le_quarter⟩ := S.cross u a b h j hA
    obtain ⟨η₂, h_eta_3, cross_property, h_cross, h_cross_result⟩ := S.cross u b c h (S.M u a b h j) hB
    have huniq : ∀ {p q : ℝ}, p ≤ q → Icc p q ⊆ Icc a c → ∀ ψ : ℝ → ℂ, ContinuousOn ψ (Icc p q) →
        (∀ x ∈ Icc p q, (u.F ⟨x, h⟩).IsRoot (ψ x)) → η p = ψ p → η q = ψ q := by
      intro p q hpq hsub ψ hψ h_psi_inclusion_eq hp
      have : PreconnectedSpace (Icc p q) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
      have hβ : Continuous fun x : Icc p q => (u, (⟨x, h⟩ : ℂ)) :=
        continuous_const.prodMk (continuous_pair_to_complex.comp (continuous_subtype_val.prodMk continuous_const))
      have := root_uniqueness_on_connected hcov (fun x : Icc p q => (u, (⟨x, h⟩ : ℂ))) hβ
        (fun x => hC.2.2 _ (hsub x.2)) (fun x => η x) (fun x => ψ x)
        ((h_coeff_eq_8.mono hsub).domRestrict) (hψ.domRestrict) (fun x => norm_eq_3 _ (hsub x.2)) (fun x => h_psi_inclusion_eq _ x.2)
        ⟨p, left_mem_Icc.2 hpq⟩ hp
      exact congrFun this ⟨q, right_mem_Icc.2 hpq⟩
    have hb : η b = S.Y (S.M u a b h j) (u, b, h) := by
      rw [huniq hA.1 (Icc_subset_Icc_right hB.1) η₁ cross_bound h_cross_prop (by rw [h_eta_prop, h_eta_le_half]), eta_le_quarter]
    have hc : η c = S.Y (S.M u b c h (S.M u a b h j)) (u, c, h) := by
      rw [huniq hB.1 (Icc_subset_Icc_left hA.1) η₂ h_eta_3 cross_property (by rw [hb, h_cross]), h_cross_result]
    rw [h_cross_result_2] at hc
    exact (S.line u c h fun t => (hB.2.1 t).2).1.injOn (mem_univ _) (mem_univ _) hc
  · refine Equiv.ext fun j => ?_
    have : PreconnectedSpace (Icc h h') := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have h_extra_46 : ∀ t : Icc h h', ext_is_good u a b t := fun t => ⟨hA.1, hA.2.1, fun x hx => hR x hx t t.2⟩
    have hlc : IsLocallyConstant fun t : Icc h h' => S.M u a b t j :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ =>
        frame_monodromy_locally_constant hcov S (fun _ => u) (fun t : Icc h h' => (t : ℝ)) continuous_const
          continuous_subtype_val h_extra_46 j t₀
    exact hlc.apply_eq_of_preconnectedSpace ⟨h', right_mem_Icc.2 hh'⟩ ⟨h, left_mem_Icc.2 hh'⟩
  · have hla : ∀ᶠ u' in 𝓝 u, ∀ t, is_wth_power_form u' a t :=
      ((continuous_id.prodMk continuous_const).tendsto u).eventually
        (S.line u a h fun t => (hA.2.1 t).1).2.2
    have hlb : ∀ᶠ u' in 𝓝 u, ∀ t, is_wth_power_form u' b t :=
      ((continuous_id.prodMk continuous_const).tendsto u).eventually
        (S.line u b h fun t => (hA.2.1 t).2).2.2
    have existence_special_eigenvector : Continuous fun z : integral_data k d × ℝ => (z.1, (⟨z.2, h⟩ : ℂ)) :=
      continuous_fst.prodMk (continuous_pair_to_complex.comp (continuous_snd.prodMk continuous_const))
    have gram_schmidt_norm_bound : ∀ᶠ u' in 𝓝 u, ∀ x ∈ Icc a b, is_wth_power_form u' x h := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
      have hx' : (u, (⟨x, h⟩ : ℂ)) ∈ {w : integral_data k d × ℂ | (w.1.F w.2).Separable} := hA.2.2 x hx
      exact (existence_special_eigenvector.tendsto (u, x)).eventually (hopen.mem_nhds hx')
    have hV : ∀ᶠ u' in 𝓝 u, ext_is_good u' a b h := by
      filter_upwards [hla, hlb, gram_schmidt_norm_bound] with u' h1 h2 h3 using ⟨hA.1, fun t => ⟨h1 t, h2 t⟩, h3⟩
    have hM : ∀ j, ∀ᶠ u' in 𝓝 u, S.M u' a b h j = S.M u a b h j := by
      intro j
      let V : Set (integral_data k d) := {v | ext_is_good v a b h}
      have complex_sign_to_zmod2 : Continuous (Subtype.val : V → integral_data k d) := continuous_subtype_val
      have := frame_monodromy_locally_constant hcov S (A := V) Subtype.val (fun _ => h) complex_sign_to_zmod2 continuous_const
        (fun v => v.2) j ⟨u, hA⟩
      rw [nhds_subtype, Filter.eventually_comap] at this
      filter_upwards [this, hV] with u' h1 h2 using h1 ⟨u', h2⟩ rfl
    rw [← Filter.eventually_all] at hM
    filter_upwards [hV, hM] with u' h1 h2 using ⟨h1, Equiv.ext h2⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
