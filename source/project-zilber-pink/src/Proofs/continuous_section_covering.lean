import Mathlib
import Proofs.smoothness_elimination_density

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.smoothness_elimination_density

open Topology Filter Set

def continuous_partial_section {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) (V : Set B) (s : B → E) : Prop := ContinuousOn s V ∧ ∀ c ∈ V, p (s c) = c

theorem section_uniqueness_on_preconnected_set {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) (hVc : IsPreconnected V) {s s' : B → E}
    (hs : continuous_partial_section p V s) (hs' : continuous_partial_section p V s') {c₀ : B} (hc₀ : c₀ ∈ V) (h0 : s c₀ = s' c₀) :
    ∀ c ∈ V, s c = s' c := by
  set u := {c | ∀ᶠ c' in 𝓝 c, s c' = s' c'}
  set v := V ∩ (fun c => (s c, s' c)) ⁻¹' (Set.diagonal E)ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have boolean_component_weight : IsOpen v := (hs.1.prodMk hs'.1).isOpen_inter_preimage hV isClosed_diagonal.isOpen_compl
  have hcover : V ⊆ u ∪ v := by
    intro c hc
    by_cases heq : s c = s' c
    · left
      have hmem : s c ∈ p ⁻¹' U := by
        show p (s c) ∈ U
        rw [hs.2 c hc]; exact hVU hc
      obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
      have h1 : ∀ᶠ c' in 𝓝 c, s c' ∈ e.source :=
        (hs.1.continuousAt (hV.mem_nhds hc)).preimage_mem_nhds (e.open_source.mem_nhds hxe)
      have h2 : ∀ᶠ c' in 𝓝 c, s' c' ∈ e.source :=
        (hs'.1.continuousAt (hV.mem_nhds hc)).preimage_mem_nhds (e.open_source.mem_nhds (heq ▸ hxe))
      filter_upwards [h1, h2, hV.mem_nhds hc] with c' h1 h2 h3
      apply e.injOn h1 h2
      rw [← hpe, hs.2 c' h3, hs'.2 c' h3]
    · right; exact ⟨hc, fun h => heq h⟩
  have hdisj : V ∩ (u ∩ v) = ∅ := by
    ext c
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨-, hcu, h_s_c_ne_zero⟩
    exact h_s_c_ne_zero.2 hcu.self_of_nhds
  rcases (isPreconnected_iff_subset_of_disjoint.1 hVc) u v hu boolean_component_weight hcover hdisj with h | h
  · intro c hc; exact (h hc).self_of_nhds
  · exact absurd h0 (h hc₀).2

theorem section_image_is_open_smoothness_elimination_density {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {U V : Set B} (hp : Continuous p) (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hVU : V ⊆ U) (hV : IsOpen V) {s : B → E} (hs : continuous_partial_section p V s) {W : Set B} (hWV : W ⊆ V)
    (hW : IsOpen W) : IsOpen (s '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hc, rfl⟩
  have hmem : s c ∈ p ⁻¹' U := by
    show p (s c) ∈ U
    rw [hs.2 c (hWV hc)]; exact hVU (hWV hc)
  obtain ⟨e, hxe, hpe⟩ := hloc (s c) hmem
  have h_comap_bound : IsOpen (W ∩ (V ∩ s ⁻¹' e.source)) :=
    hW.inter (hs.1.isOpen_inter_preimage hV e.open_source)
  have hO : IsOpen (e.source ∩ p ⁻¹' (W ∩ (V ∩ s ⁻¹' e.source))) :=
    e.open_source.inter (h_comap_bound.preimage hp)
  refine Filter.mem_of_superset (hO.mem_nhds ⟨hxe, ?_⟩) ?_
  · show p (s c) ∈ W ∩ (V ∩ s ⁻¹' e.source)
    rw [hs.2 c (hWV hc)]; exact ⟨hc, hWV hc, hxe⟩
  · rintro y ⟨hy, hy_witness, hyV, unique_derivation_implies_homogeneous_irreducibility⟩
    refine ⟨p y, hy_witness, ?_⟩
    apply e.injOn unique_derivation_implies_homogeneous_irreducibility hy
    rw [← hpe, hs.2 _ hyV]

theorem covering_map_criterion_smoothness_elimination_density_2 {E B : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B]
    [LocallyConnectedSpace B]
    (p : E → B) (U : Set B) (G : Set (E → E)) (hp : Continuous p) (hU : IsOpen U)
    (hloc : IsLocalHomeomorphOn p (p ⁻¹' U))
    (hG : ∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x)
    (hK : ∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) :
    IsCoveringMapOn p U := by
  intro b hb
  obtain ⟨K, hKc, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hK b hb
  have h_main_14 : ∀ e ∈ K ∩ p ⁻¹' {b}, e ∈ p ⁻¹' U := fun e he => by
    have h2 : p e = b := he.2
    show p e ∈ U
    rw [h2]; exact hb
  choose ch h_ch h_choice_9 using hloc
  have hFc : IsCompact (K ∩ p ⁻¹' {b}) := hKc.inter_right (isClosed_singleton.preimage hp)
  have h_exists_f : IsDiscrete (K ∩ p ⁻¹' {b}) :=
    IsDiscrete.of_openPartialHomeomorph p inter_subset_right
      (fun e he => ⟨ch e (h_main_14 e he), h_ch e (h_main_14 e he), (h_choice_9 e (h_main_14 e he)).symm⟩)
  have h_fund_domain_finite : (K ∩ p ⁻¹' {b}).Finite := hFc.finite h_exists_f
  have : Finite ↥(K ∩ p ⁻¹' {b}) := h_fund_domain_finite.to_subtype
  set W := ⋃ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (h_main_14 k.1 k.2)).source with h_span
  have h_is_open_w : IsOpen W := isOpen_iUnion fun k => (ch k.1 (h_main_14 k.1 k.2)).open_source
  have hC : IsClosed (p '' (K \ W)) := ((hKc.diff h_is_open_w).image hp).isClosed
  have h_base_param_eq : b ∉ p '' (K \ W) := by
    rintro ⟨k, ⟨h_log_le_sub_one_2, local_witness⟩, hpk⟩
    apply local_witness
    exact mem_iUnion.2 ⟨⟨k, h_log_le_sub_one_2, hpk⟩, h_ch k _⟩
  have h_cone_measure_decomp : ∀ k : ↥(K ∩ p ⁻¹' {b}), b ∈ (ch k.1 (h_main_14 k.1 k.2)).target := by
    intro k
    have h1 := (ch k.1 (h_main_14 k.1 k.2)).map_source (h_ch k.1 (h_main_14 k.1 k.2))
    rw [← h_choice_9 k.1 (h_main_14 k.1 k.2)] at h1
    have h2 : p k.1 = b := k.2.2
    rwa [h2] at h1
  have hN : U ∩ (p '' (K \ W))ᶜ ∩ (⋂ k : ↥(K ∩ p ⁻¹' {b}), (ch k.1 (h_main_14 k.1 k.2)).target) ∩
      {b' | ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k} ∈ 𝓝 b :=
    inter_mem (inter_mem (inter_mem (hU.mem_nhds hb) (hC.isOpen_compl.mem_nhds h_base_param_eq))
      ((Filter.iInter_mem).2 fun k => (ch k.1 (h_main_14 k.1 k.2)).open_target.mem_nhds (h_cone_measure_decomp k))) homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨V, ⟨hVo, le_valuation_subring, open_connected_prop⟩, h_disj_property⟩ := (LocallyConnectedSpace.open_connected_basis b).mem_iff.1 hN
  have hVU : V ⊆ U := fun c hc => (h_disj_property hc).1.1.1
  have hfl_result : IsLocalHomeomorphOn p (p ⁻¹' U) := fun x hx => ⟨ch x hx, h_ch x hx, h_choice_9 x hx⟩
  have cone_witt_cond : ∀ x, p x ∈ V → ∃ s, continuous_partial_section p V s ∧ s (p x) = x := by
    intro x hx
    obtain ⟨⟨⟨-, hxC⟩, h_prod_ne_zero⟩, h_g_def_2⟩ := h_disj_property hx
    obtain ⟨g, hg, k, hk, rfl⟩ := h_g_def_2 x rfl
    have hpk : p k = p (g k) := ((hG g hg).2 k).symm
    have local_witness : k ∈ W := by
      by_contra local_witness
      exact hxC ⟨k, ⟨hk, local_witness⟩, hpk⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 local_witness
    set e := ch j.1 (h_main_14 j.1 j.2) with he
    have h_good_limit_2 : V ⊆ e.target := fun c hc => mem_iInter.1 (h_disj_property hc).1.2 j
    refine ⟨fun c => g (e.symm c), ⟨(hG g hg).1.comp_continuousOn (e.continuousOn_symm.mono h_good_limit_2), ?_⟩, ?_⟩
    · intro c hc
      show p (g (e.symm c)) = c
      rw [(hG g hg).2, h_choice_9 j.1 (h_main_14 j.1 j.2)]
      exact e.right_inv (h_good_limit_2 hc)
    · show g (e.symm (p (g k))) = g k
      rw [← hpk, h_choice_9 j.1 (h_main_14 j.1 j.2), ← he, e.left_inv hj]
  have hdisc : DiscreteTopology ↥(p ⁻¹' {b}) :=
    (IsDiscrete.of_openPartialHomeomorph p (subset_refl (p ⁻¹' {b}))
      (fun e he => by
        have hmem : e ∈ p ⁻¹' U := by
          have h2 : p e = b := he
          show p e ∈ U
          rw [h2]; exact hb
        exact ⟨ch e hmem, h_ch e hmem, (h_choice_9 e hmem).symm⟩)).to_subtype
  rcases isEmpty_or_nonempty ↥(p ⁻¹' {b}) with hemp | kernel_nonzero
  · refine IsEvenlyCovered.of_preimage_eq_empty _ (hVo.mem_nhds le_valuation_subring) ?_
    ext x
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨s, hs, -⟩ := cone_witt_cond x hx
    exact hemp.false ⟨s b, hs.2 b le_valuation_subring⟩
  · have hσ : ∀ i : ↥(p ⁻¹' {b}), ∃ s, continuous_partial_section p V s ∧ s b = i.1 := fun i => by
      have h2 : p i.1 = b := i.2
      obtain ⟨s, hs, hsi⟩ := cone_witt_cond i.1 (by rw [h2]; exact le_valuation_subring)
      exact ⟨s, hs, by rw [h2] at hsi; exact hsi⟩
    choose σ bounded_dependence_2 decomp_partition using hσ
    have : Nonempty (B → E) := ⟨fun _ => (Classical.arbitrary ↥(p ⁻¹' {b})).1⟩
    have h_zero_locus_prop : ∀ i {W' : Set B}, W' ⊆ V → p ⁻¹' W' ∩ σ i '' V = σ i '' W' := by
      intro i W' hW'
      ext y
      constructor
      · rintro ⟨hy, c, hc, rfl⟩
        have : p (σ i c) = c := (bounded_dependence_2 i).2 c hc
        exact ⟨c, by rw [mem_preimage, this] at hy; exact hy, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, c, hW' hc, rfl⟩
        rw [mem_preimage, (bounded_dependence_2 i).2 c (hW' hc)]; exact hc
    have h_c_prime_2 : ∀ i j : ↥(p ⁻¹' {b}), ∀ c ∈ V, ∀ c' ∈ V, σ i c = σ j c' → i = j := by
      intro i j c hc c' hc' h
      have hcc : c = c' := by
        have := congrArg p h
        rwa [(bounded_dependence_2 i).2 c hc, (bounded_dependence_2 j).2 c' hc'] at this
      subst hcc
      have := section_uniqueness_on_preconnected_set hfl_result hVU hVo open_connected_prop.isPreconnected (bounded_dependence_2 i) (bounded_dependence_2 j) hc h b le_valuation_subring
      apply Subtype.ext
      rw [← decomp_partition i, ← decomp_partition j, this]
    let t := hVo.trivializationDiscrete (f := p) (fun i : ↥(p ⁻¹' {b}) => σ i '' V) V
      (fun i W' hW' => by
        rw [h_zero_locus_prop i hW']
        constructor
        · intro h_intro_var_44
          exact section_image_is_open_smoothness_elimination_density hp hfl_result hVU hVo (bounded_dependence_2 i) hW' h_intro_var_44
        · intro hO
          have h1 := (bounded_dependence_2 i).1.isOpen_inter_preimage hVo hO
          convert h1 using 1
          ext c
          constructor
          · intro hc; exact ⟨hW' hc, c, hc, rfl⟩
          · rintro ⟨hc, c', hc', hcc⟩
            have := congrArg p hcc
            rw [(bounded_dependence_2 i).2 c' (hW' hc'), (bounded_dependence_2 i).2 c hc] at this
            rw [← this]; exact hc'
            )
      (fun i => by
        rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
        have e1 := (bounded_dependence_2 i).2 c hc
        have e2 := (bounded_dependence_2 i).2 c' hc'
        rw [e1, e2] at h
        rw [h])
      (fun i c hc => ⟨σ i c, ⟨c, hc, rfl⟩, (bounded_dependence_2 i).2 c hc⟩)
      (fun i j hij => by
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨c, hc, rfl⟩ ⟨c', hc', h⟩
        exact hij (h_c_prime_2 j i c' hc' c hc h).symm)
      (fun x hx => by
        obtain ⟨s, hs, hsx⟩ := cone_witt_cond x hx
        set i : ↥(p ⁻¹' {b}) := ⟨s b, hs.2 b le_valuation_subring⟩
        have := section_uniqueness_on_preconnected_set hfl_result hVU hVo open_connected_prop.isPreconnected hs (bounded_dependence_2 i) le_valuation_subring (decomp_partition i).symm (p x) hx
        exact mem_iUnion.2 ⟨i, p x, hx, by rw [← this, hsx]⟩)
    exact IsEvenlyCovered.of_trivialization (t := t) le_valuation_subring


theorem existence_of_bounded_solution_instance : function_growth_property := by
  intro E B _ _ _ _ _
  exact covering_map_criterion_smoothness_elimination_density_2

end almost_complex_lattice_automorphic.smoothness_elimination_density
