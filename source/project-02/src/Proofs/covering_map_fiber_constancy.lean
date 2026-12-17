import Mathlib

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.smooth_approximation_tools_2.covering_map_topology.connected_component_topology

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem connected_component_open {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (hw_2 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v frame_derivative_formula
  have h_t_sub : v ∈ W := connectedComponentIn_subset W x frame_derivative_formula
  obtain ⟨N, h_cross_ratio, hN, norm_times_unit⟩ := hloc v (hw_2 h_t_sub) W (hW.mem_nhds h_t_sub)
  rw [connectedComponentIn_eq frame_derivative_formula]
  exact Filter.mem_of_superset norm_times_unit (hN.subset_connectedComponentIn (mem_of_mem_nhds norm_times_unit) h_cross_ratio)

theorem covering_map_constant_fiber (f : Y → Z) (Ω : Set Z) (d : ℕ) (sym_implies : IsOpen Ω) (hc : IsConnected Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn f Ω) (hcard : ∀ x ∈ Ω, (f ⁻¹' {x}).encard = d) (z : Y) (hz : f z ∈ Ω) :
    ∃ e : ℕ, 0 < e ∧ IsCoveringMapOn (f ∘ ((↑) : connectedComponentIn (f ⁻¹' Ω) z → Y)) Ω ∧
      ∀ x ∈ Ω, ((f ∘ ((↑) : connectedComponentIn (f ⁻¹' Ω) z → Y)) ⁻¹' {x}).encard = e := by
  set C := connectedComponentIn (f ⁻¹' Ω) z with hC
  set g : C → Z := f ∘ (↑) with hg
  have h_intro_13 : C ⊆ f ⁻¹' Ω := connectedComponentIn_subset _ _
  have alg_elem_in_bot_over_alg_closed : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (h_intro_13 c.2)).comp continuous_subtype_val.continuousAt
  have key : ∀ x ∈ Ω, ∃ V : Set Z, V ∈ 𝓝 x ∧ IsEvenlyCovered g x (g ⁻¹' {x}) ∧
      ∀ x' ∈ V, (g ⁻¹' {x'}).encard = (g ⁻¹' {x}).encard := by
    intro x hx
    obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
    set V := connectedComponentIn (U ∩ Ω) x
    have hVo : IsOpen V := connected_component_open hloc (hU.inter sym_implies) inter_subset_right x
    have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
    have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
    have h_pullback_eq : IsPreconnected V := isPreconnected_connectedComponentIn
    let s : (f ⁻¹' {x}) → V → Y := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
    have h_f_sj_eq_snd : ∀ j v, f (s j v) = v.1 := fun j v => by
      have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
      simp only [Homeomorph.apply_symm_apply] at this
      exact this.symm
    have h_second_eq_index : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
      change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
      rw [Homeomorph.apply_symm_apply]
    have h_continuous_s : ∀ j, Continuous (s j) := fun j => continuous_subtype_val.comp
      (H.symm.continuous.comp (Continuous.prodMk
        ((continuous_subtype_val).subtype_mk _) continuous_const))
    have h_preimage_omega : ∀ j v, s j v ∈ f ⁻¹' Ω := fun j v => by
      simp only [mem_preimage, h_f_sj_eq_snd]; exact (hVU v.2).2
    have lintegral_tsum_ite_eq_change_of_vars : ∀ j (v w : V), s j v ∈ C → s j w ∈ C := by
      intro j v w frame_derivative_formula
      have : PreconnectedSpace V := Subtype.preconnectedSpace h_pullback_eq
      have hR : IsPreconnected (range (s j)) := isPreconnected_range (h_continuous_s j)
      rw [hC, connectedComponentIn_eq frame_derivative_formula]
      exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 (h_preimage_omega j))
        (mem_range_self w)
    have det_equals : ∀ (y : Y) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
      intro y hy
      have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
        Prod.ext (Subtype.ext (hH _)) rfl
      change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
      rw [← h1, Homeomorph.symm_apply_apply]
    let J : Set (f ⁻¹' {x}) := {j | s j ⟨x, hxV⟩ ∈ C}
    have left_kernel_of_one_minus_eps : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨c.1, (hVU hc).1⟩).2 ∈ J := fun c hc =>
      lintegral_tsum_ite_eq_change_of_vars _ ⟨f c.1, hc⟩ ⟨x, hxV⟩ (by rw [det_equals c.1 hc]; exact c.2)
    have : DiscreteTopology J := by have := inst; infer_instance
    let H' : g ⁻¹' V ≃ₜ V × J :=
      { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨c.1.1, (hVU c.2).1⟩).2, left_kernel_of_one_minus_eps c.1 c.2⟩)
        invFun := fun p => ⟨⟨s p.2.1 p.1, lintegral_tsum_ite_eq_change_of_vars _ ⟨x, hxV⟩ p.1 p.2.2⟩,
          show f (s _ _) ∈ V by rw [h_f_sj_eq_snd]; exact p.1.2⟩
        left_inv := fun c => Subtype.ext (Subtype.ext (det_equals c.1.1 c.2))
        right_inv := fun p => by
          refine Prod.ext (Subtype.ext (h_f_sj_eq_snd _ _)) (Subtype.ext (h_second_eq_index _ _ _))
        continuous_toFun := by
          refine Continuous.prodMk ((alg_elem_in_bot_over_alg_closed.comp continuous_subtype_val).subtype_mk _) ?_
          exact (continuous_snd.comp (H.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
        continuous_invFun := by
          refine ((continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
            ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _ }
    have homogeneous_form_eval_diophantine_approximation_main_2 : IsEvenlyCovered g x J := ⟨inferInstance, V, hxV, hVo, hVo.preimage alg_elem_in_bot_over_alg_closed, H', fun _ => rfl⟩
    have h_factorization_11 : ∀ x' (hx' : x' ∈ V), (g ⁻¹' {x'}).encard = (univ : Set J).encard := by
      intro x' hx'
      let φ : J → C := fun j => ⟨s j.1 ⟨x', hx'⟩, lintegral_tsum_ite_eq_change_of_vars _ ⟨x, hxV⟩ ⟨x', hx'⟩ j.2⟩
      have hinj : Function.Injective φ := by
        intro j k hjk
        have h1 := h_second_eq_index j.1 ⟨x', hx'⟩ (by show f (s _ _) ∈ U; rw [h_f_sj_eq_snd]; exact (hVU hx').1)
        have h2 := h_second_eq_index k.1 ⟨x', hx'⟩ (by show f (s _ _) ∈ U; rw [h_f_sj_eq_snd]; exact (hVU hx').1)
        have h3 := congrArg Subtype.val hjk
        change s j.1 ⟨x', hx'⟩ = s k.1 ⟨x', hx'⟩ at h3
        apply Subtype.ext
        rw [← h1, ← h2]
        simp only [h3]
      have h_zero_locus_prop : g ⁻¹' {x'} = φ '' univ := by
        ext c
        simp only [mem_preimage, mem_singleton_iff, image_univ, mem_range]
        constructor
        · intro hc
          change f c.1 = x' at hc
          subst hc
          refine ⟨⟨_, left_kernel_of_one_minus_eps c hx'⟩, Subtype.ext ?_⟩
          exact det_equals c.1 hx'
        · rintro ⟨j, rfl⟩
          exact h_f_sj_eq_snd _ _
      rw [h_zero_locus_prop, hinj.injOn.encard_image]
    refine ⟨V, hVo.mem_nhds hxV, homogeneous_form_eval_diophantine_approximation_main_2.to_isEvenlyCovered_preimage, fun x' hx' => ?_⟩
    rw [h_factorization_11 x' hx', h_factorization_11 x hxV]
  have : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp hc
  have hlc : IsLocallyConstant fun x : Ω => (g ⁻¹' {x.1}).encard := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨V, hV, -, hVc⟩ := key x.1 x.2
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hV] with x' hx'
    exact hVc x'.1 hx'
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hconst : ∀ x ∈ Ω, (g ⁻¹' {x}).encard = (g ⁻¹' {f z}).encard := fun x hx =>
    hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨f z, hz⟩
  have hle : (g ⁻¹' {f z}).encard ≤ d := by
    rw [← hcard _ hz]
    exact encard_le_encard_of_injOn (fun c hc => hc) Subtype.val_injective.injOn
  have hpos : (g ⁻¹' {f z}).encard ≠ 0 := by
    rw [Set.encard_ne_zero]
    exact ⟨⟨z, hzC⟩, rfl⟩
  have hfin : (g ⁻¹' {f z}).encard ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  refine ⟨(g ⁻¹' {f z}).encard.toNat, ?_, fun x hx => (key x hx).choose_spec.2.1, fun x hx => ?_⟩
  · rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hfin]
    exact pos_iff_ne_zero.2 hpos
  · rw [ENat.natCast_toNat hfin]
    exact hconst x hx

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds.smooth_approximation_tools_2.covering_map_topology.connected_component_topology
