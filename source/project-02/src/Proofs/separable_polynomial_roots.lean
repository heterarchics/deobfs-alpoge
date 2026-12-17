import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open step_finite_decomposition

private lemma monic_poly_factors_linear {d : ℕ} (b : Fin d → ℂ) (h_nat_degree_bound_3 : (pad_with_N b).Monic)
    (total_coeff_degree : (pad_with_N b).natDegree = d) : ∃ y : Fin d → ℂ, pad_with_N b = ∏ i, (X - C (y i)) := by
  have hroots : Multiset.card (pad_with_N b).roots = (pad_with_N b).natDegree :=
    splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hlen : (pad_with_N b).roots.toList.length = d := by rw [Multiset.length_toList, hroots, total_coeff_degree]
  refine ⟨fun i => (pad_with_N b).roots.toList.getD i 0, ?_⟩
  have key : ∀ (l : List ℂ) (n : ℕ), l.length = n →
      ∏ i : Fin n, (X - C (l.getD i 0)) = (l.map fun a => X - C a).prod := by
    intro l n h
    subst h
    rw [← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [key _ _ hlen]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_nat_degree_bound_3 hroots,
    ← Multiset.coe_toList (pad_with_N b).roots]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma separable_polynomials_are_open (root_continuity_axiom_2 : root_continuity_axiom) (d : ℕ) :
    IsOpen {b : Fin d → ℂ | (pad_with_N b).Separable} := by
  have hinj : IsOpen {y : Fin d → ℂ | Function.Injective y} := by
    have : {y : Fin d → ℂ | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
      ext y
      simp [Function.Injective]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  obtain ⟨h_nat_degree_bound_3, total_coeff_degree, -, -, box_extension_bound⟩ := root_continuity_axiom_2 d b
  obtain ⟨y, hy⟩ := monic_poly_factors_linear b h_nat_degree_bound_3 total_coeff_degree
  change (pad_with_N b).Separable at hb
  rw [hy, separable_prod_X_sub_C_iff] at hb
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hinj y hb
  filter_upwards [box_extension_bound y hy δ hδ] with b' ⟨y', hy', h_approx_bound_7⟩
  rw [hy', separable_prod_X_sub_C_iff]
  exact hball (by rwa [mem_ball, dist_eq_norm])

private lemma finite_set_avoided_near_point {s : Set ℂ} (hs : s.Finite) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ s := by
  have : ∀ᶠ w in 𝓝 z, w ∉ s \ {z} :=
    (hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w h1 h2
  exact fun hw => h1 ⟨hw, h2⟩

theorem main_result_holds_4 : prop_j_implication_chain := by
  intro root_continuity_axiom_2 monodromy_axioms_2 continuous_lift_convex homotopy_endpoint_cont prop_i_chain_root_monodromy k d Q A Ω v hR H x x' g hH hnorm
    hper h_diff_on hx0 h_iterate_succ
  classical
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  let W : Set (ℝ × ℂ) := {p | (H p).good_function_structure_probabilistic_independence_bounds}
  have h_witness_98 : IsOpen W := by
    have : W = (fun p => (H p).2) ⁻¹' {b | (pad_with_N b).Separable} := by
      ext p
      exact Iff.intro (fun h => h.2) (fun h => And.intro (hnorm p) h)
    rw [this]
    exact (separable_polynomials_are_open root_continuity_axiom_2 (d + 2)).preimage (continuous_snd.comp hH)
  let S : ℝ → Set ℂ := fun θ => {l | (θ, l) ∈ W}
  obtain ⟨e, he, heH⟩ : ∃ e : ℝ → ℂ → good_function_structure_probabilistic_independence_bounds k (d + 2), (∀ θ l (h : l ∈ S θ), e θ l = ⟨H (θ, l), h⟩) ∧
      ∀ θ θ' l, H (θ, l) = H (θ', l) → e θ l = e θ' l := by
    refine ⟨fun θ l => if h : (H (θ, l)).good_function_structure_probabilistic_independence_bounds then ⟨H (θ, l), h⟩ else x 0, fun θ l h => ?_, fun θ θ' l h => ?_⟩
    · have h' : (H (θ, l)).good_function_structure_probabilistic_independence_bounds := h
      simp [h']
    · simp only [h]
  have hS0 : ∀ θ, (0 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 0)).good_function_structure_probabilistic_independence_bounds
    rw [← (h_diff_on θ).2.1]
    exact (x θ).2
  have hS1 : ∀ θ, (1 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 1)).good_function_structure_probabilistic_independence_bounds
    rw [← (h_diff_on θ).2.2]
    exact (x' θ).2
  have hex : ∀ θ, e θ 0 = x θ := fun θ => by
    rw [he θ 0 (hS0 θ)]
    exact Subtype.ext (h_diff_on θ).2.1.symm
  have hex' : ∀ θ, e θ 1 = x' θ := fun θ => by
    rw [he θ 1 (hS1 θ)]
    exact Subtype.ext (h_diff_on θ).2.2.symm
  have h_preconnected_2 : ∀ θ, IsPreconnected (S θ) := fun θ => by
    have : S θ = {l | ¬(H (θ, l)).good_function_structure_probabilistic_independence_bounds}ᶜ := by
      ext l
      simp [S, W]
    rw [this]
    exact ((h_diff_on θ).1.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have box_extension_bound : ∀ θ z, ∀ᶠ l in 𝓝[≠] z, l ∈ S θ := fun θ z => by
    filter_upwards [finite_set_avoided_near_point (h_diff_on θ).1 z] with l hl
    show (H (θ, l)).good_function_structure_probabilistic_independence_bounds
    simpa using hl
  have euler_eval_in_span : ContinuousOn (fun p : ℝ × ℂ => e p.1 p.2) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun p : ℝ × ℂ => e p.1 p.2) = fun p => ⟨H p.1, p.2⟩ := by
      funext p
      exact he p.1.1 p.1.2 p.2
    rw [this]
    exact (hH.comp continuous_subtype_val).subtype_mk _
  have bilinear_form_action_on_e_j : ∀ θ, ContinuousOn (e θ) (S θ) := fun θ =>
    euler_eval_in_span.comp (Continuous.prodMk_right θ).continuousOn
      (fun _ hl => hl : MapsTo (fun l : ℂ => (θ, l)) (S θ) W)
  have hxc : Continuous x := continuous_induced_rng.2 <| by
    have : Subtype.val ∘ x = fun θ => H (θ, 0) := funext fun θ => (h_diff_on θ).2.1
    rw [this]
    exact hH.comp (Continuous.prodMk_left 0)
  have sym_implies : IsClopen Ω := hR.1
  have h_sub_eq : ∀ θ, x θ ∈ Ω := fun θ =>
    (isPreconnected_range hxc).subset_isClopen sym_implies ⟨x 0, mem_range_self 0, hx0⟩ (mem_range_self θ)
  have e_in_omega : ∀ θ, ∀ l ∈ S θ, e θ l ∈ Ω := fun θ l hl =>
    ((h_preconnected_2 θ).image _ (bilinear_form_action_on_e_j θ)).subset_isClopen sym_implies
      ⟨e θ 0, mem_image_of_mem _ (hS0 θ), by rw [hex θ]; exact h_sub_eq θ⟩ (mem_image_of_mem _ hl)
  have h_deriv_bound_7 : ∀ θ, ∀ z ∈ univ \ S θ, monodromy_group_property A.G A.π (fun s => e θ (z + s)) (· = 1) := by
    intro θ z _
    obtain ⟨O, hO, hloc⟩ := prop_i_chain_root_monodromy k d Q A Ω v hR (H (θ, z)) (hnorm _)
    have h1 : ∀ᶠ l in 𝓝 z, H (θ, l) ∈ O :=
      (hH.comp (Continuous.prodMk_right θ)).continuousAt.preimage_mem_nhds hO
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (box_extension_bound θ z))
    unfold monodromy_group_property
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with r hr γ h_continuous_2 h_gamma_prop g' hg'
    have hdist : ∀ φ : ℝ, dist (z + circleMap 0 r φ) z = r := fun φ => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hr.1]
    have hmem : ∀ φ : ℝ, z + circleMap 0 r φ ∈ S θ := fun φ => by
      refine hb₂ ((hdist φ).trans_lt (hr.2.trans_le (min_le_right _ _))) ?_
      intro h
      have := hdist φ
      rw [h, dist_self] at this
      exact hr.1.ne this
    have h_bounded_dependence_38 : Continuous fun φ => e θ (z + circleMap 0 r φ) :=
      (bilinear_form_action_on_e_j θ).comp_continuous (continuous_const.add (continuous_circleMap 0 r)) hmem
    have hl : has_lift_with_monodromy A (fun φ => e θ (z + circleMap 0 r φ)) g' :=
      ((monodromy_axioms_2 _ A g').1 _ h_bounded_dependence_38).1 γ h_continuous_2 h_gamma_prop hg'
    refine hloc _ g' (e_in_omega θ _ (hmem 0)) (fun φ => ?_) hl
    show (e θ (z + circleMap 0 r φ)).1 ∈ O
    rw [he θ _ (hmem φ)]
    exact hb₁ ((hdist φ).trans_lt (hr.2.trans_le (min_le_left _ _)))
  obtain ⟨γ, h_continuous_2, h_gamma_prop, h_n⟩ := h_iterate_succ
  have hlift : ∀ θ, ∃ τ : ℂ → A.Z, ContinuousOn τ (S θ) ∧ τ 0 = γ θ ∧ ∀ s, A.π (τ s) = e θ s := by
    intro θ
    obtain ⟨-, hl⟩ := continuous_lift_convex (good_function_structure_probabilistic_independence_bounds k (d + 2)) A.Z A.G A.π (e θ) univ (S θ) A.principal isOpen_univ
      convex_univ (subset_univ _) (fun z _ => box_extension_bound θ z) (bilinear_form_action_on_e_j θ) (h_deriv_bound_7 θ)
    exact hl 0 (γ θ) (by rw [h_gamma_prop, hex])
  choose τ h_scaling_factor g_nonzero_tau h_tau_prop using hlift
  have weighted_monomial_function : Continuous fun θ => τ θ 1 :=
    homotopy_endpoint_cont ℝ (good_function_structure_probabilistic_independence_bounds k (d + 2)) A.Z A.π W (fun p => τ p.1 p.2) hcov h_witness_98
      (euler_eval_in_span.congr fun p _ => h_tau_prop p.1 p.2) (fun θ => ⟨hS0 θ, hS1 θ, h_preconnected_2 θ, h_scaling_factor θ⟩)
      (by convert h_continuous_2 using 1; funext θ; exact g_nonzero_tau θ)
  have h_periodic_3 : S (2 * Real.pi) = S 0 := by
    ext l
    show (H _).good_function_structure_probabilistic_independence_bounds ↔ (H _).good_function_structure_probabilistic_independence_bounds
    rw [hper]
  have h_periodic_2 : e (2 * Real.pi) = e 0 := funext fun l => heH _ _ l (hper l)
  have huniq : τ (2 * Real.pi) 1 = g • τ 0 1 := by
    have : PreconnectedSpace (S 0) := isPreconnected_iff_preconnectedSpace.1 (h_preconnected_2 0)
    have h1 : Continuous fun w : S 0 => τ (2 * Real.pi) w := by
      have := h_scaling_factor (2 * Real.pi)
      rw [h_periodic_3] at this
      exact continuousOn_iff_continuous_domRestrict.1 this
    have h2 : Continuous fun w : S 0 => g • τ 0 w :=
      (A.principal.cont g).comp (continuousOn_iff_continuous_domRestrict.1 (h_scaling_factor 0))
    have := hcov.eq_of_comp_eq h1 h2
      (funext fun w => by
        show A.π (τ (2 * Real.pi) w) = A.π (g • τ 0 w)
        rw [h_tau_prop, A.principal.inv, h_tau_prop, h_periodic_2])
      ⟨0, hS0 0⟩ (by
        show τ (2 * Real.pi) 0 = g • τ 0 0
        rw [g_nonzero_tau, g_nonzero_tau, h_n])
    exact congrFun this ⟨1, hS1 0⟩
  refine ⟨by rw [← hex' 0]; exact e_in_omega 0 1 (hS1 0), ?_⟩
  unfold has_lift_with_monodromy
  exact ⟨fun θ => τ θ 1, weighted_monomial_function, fun θ => by rw [h_tau_prop, hex'], huniq⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
