import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.separable_root_permutation_action

attribute [local instance] arrowAction

private lemma separable_polynomial_implies_injective_roots {d : ℕ} {y : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable) : Function.Injective y := by
  have hroots : (∏ i, (X - C (y i))).roots = Finset.univ.val.map y := by
    rw [Finset.prod_eq_multiset_prod,
      show (fun i => X - C (y i)) = (fun a : ℂ => X - C a) ∘ y from rfl, ← Multiset.map_map,
      roots_multiset_prod_X_sub_C]
  have hnd := nodup_roots hsep
  rw [hroots, Fin.univ_val_map, Multiset.coe_nodup] at hnd
  exact List.nodup_ofFn.mp hnd

private lemma poly_roots_permutation {d : ℕ} {y z : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable)
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) : ∃ σ : Equiv.Perm (Fin d), z = y ∘ σ := by
  have hy := separable_polynomial_implies_injective_roots hsep
  have hz := separable_polynomial_implies_injective_roots (h ▸ hsep)
  have hmem : ∀ i, ∃ j, y j = z i := by
    intro i
    have h0 : (∏ j, (X - C (z j))).eval (z i) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [← h, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    simp only [eval_sub, eval_X, eval_C] at hj
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun i i' hii' => hz (by rw [← hτ, ← hτ, hii'])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi), ?_⟩
  funext i
  simp [hτ]

private lemma monic_splits_has_roots {d : ℕ} (h_s_eq_2 : root_continuity_axiom) (b : Fin d → ℂ) :
    ∃ y : Fin d → ℂ, pad_with_N b = ∏ i, (X - C (y i)) := by
  obtain ⟨h_nat_degree_bound_3, total_coeff_degree, -⟩ := h_s_eq_2 d b
  have h_splits_2 := (IsAlgClosed.splits (pad_with_N b)).eq_prod_roots_of_monic h_nat_degree_bound_3
  have hcard : Multiset.card (pad_with_N b).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, total_coeff_degree]
  obtain ⟨l, hl⟩ := Quot.exists_rep (pad_with_N b).roots
  have hlen : l.length = d := by rw [← hcard, ← hl]; rfl
  subst hlen
  refine ⟨l.get, ?_⟩
  rw [Finset.prod_eq_multiset_prod,
    show (fun i => X - C (l.get i)) = (fun a : ℂ => X - C a) ∘ l.get from rfl, ← Multiset.map_map,
    Fin.univ_val_map, List.ofFn_get, h_splits_2]
  congr
  exact hl.symm

private theorem perm_fin_continuous_const_smul (d : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ => continuous_pi fun _ => continuous_apply _⟩

private theorem perm_fin_properly_discontinuous_smul (d : ℕ) :
    ProperlyDiscontinuousSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ _ => Set.toFinite _⟩

attribute [local instance] perm_fin_continuous_const_smul perm_fin_properly_discontinuous_smul

private lemma injective_vector_trivial_stabilizer {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) :
    MulAction.stabilizer (Equiv.Perm (Fin d)) y = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  rw [MulAction.mem_stabilizer_iff] at hσ
  have hinv : σ⁻¹ = 1 := Equiv.ext fun i => hy (congrFun hσ i)
  exact inv_eq_one.mp hinv

private lemma perm_compose_in_orbit {d : ℕ} (y : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    y ∘ σ ∈ MulAction.orbit (Equiv.Perm (Fin d)) y :=
  ⟨σ⁻¹, funext fun i => show y ((σ⁻¹)⁻¹ • i) = y (σ i) by rw [inv_inv]; rfl⟩

theorem continuous_root_selection_on_convex_open_set (h_s_eq_2 : root_continuity_axiom) {d : ℕ} {Ω : Set ℂ} (sym_implies : Convex ℝ Ω)
    (h_is_open_2 : IsOpen Ω) {c : ℂ → Fin d → ℂ} (hc : ContinuousOn c Ω)
    (hsep : ∀ w ∈ Ω, (pad_with_N (c w)).Separable) :
    ∃ F : ℂ → Fin d → ℂ, ContinuousOn F Ω ∧ ∀ w ∈ Ω, pad_with_N (c w) = ∏ i, (X - C (F w i)) := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exact ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
  choose r hr using fun w => monic_splits_has_roots h_s_eq_2 (c w)
  have h_separable_7 : ∀ w ∈ Ω, (∏ i, (X - C (r w i))).Separable := fun w hw => hr w ▸ hsep w hw
  let p : (Fin d → ℂ) → Quotient (MulAction.orbitRel (Equiv.Perm (Fin d)) (Fin d → ℂ)) :=
    Quotient.mk _
  have hp : Continuous p := continuous_quotient_mk'
  have block_to_move_alt := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Equiv.Perm (Fin d))
    (E := Fin d → ℂ)
  have : ContractibleSpace Ω := sym_implies.contractibleSpace kernel_nonzero
  have : LocallyPathConnectedSpace Ω := h_is_open_2.locallyPathConnectedSpace
  have hγ : Continuous fun w : Ω => p (r w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hp.continuousAt.preimage_mem_nhds hU)
    have box_extension_bound := (h_s_eq_2 d (c w)).2.2.2.2 (r w) (hr w) δ hδ
    have h_aeval_eq_submodule : ContinuousAt (fun w' : Ω => c w') w :=
      (hc.continuousAt (h_is_open_2.mem_nhds w.2)).comp continuous_subtype_val.continuousAt
    filter_upwards [h_aeval_eq_submodule.eventually box_extension_bound] with w' ⟨y', hy', hdist⟩
    obtain ⟨σ, hσ⟩ := poly_roots_permutation (h_separable_7 w' w'.2) ((hr w').symm.trans hy')
    have hpy : p (r w') = p y' := by
      rw [hσ]; exact (Quotient.sound (perm_compose_in_orbit _ σ)).symm
    rw [Set.mem_preimage, hpy]
    exact hball (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨w₀, hw₀⟩ := kernel_nonzero
  obtain ⟨F, ⟨-, hF⟩, -⟩ := block_to_move_alt.existsUnique_continuousMap_lifts ⟨_, hγ⟩ (a₀ := ⟨w₀, hw₀⟩)
    (e₀ := r w₀) rfl fun w =>
      ⟨r w, injective_vector_trivial_stabilizer (separable_polynomial_implies_injective_roots (h_separable_7 w w.2)), rfl⟩
  refine ⟨fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0, ?_, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    simp [Set.domRestrict]
  · have h_nested_poly_bounded : p (F ⟨w, hw⟩) = p (r w) := congrFun hF ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := Quotient.exact h_nested_poly_bounded
    simp only [hw, ↓reduceDIte, ← hσ]
    rw [hr w]
    exact (Equiv.prod_comp σ⁻¹ fun i => X - C (r w i)).symm

theorem root_selection_unique_up_to_permutation {d : ℕ} {Ω : Set ℂ} (sym_implies : IsPreconnected Ω)
    {c F G : ℂ → Fin d → ℂ} (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hsep : ∀ w ∈ Ω, (pad_with_N (c w)).Separable)
    (hFc : ∀ w ∈ Ω, pad_with_N (c w) = ∏ i, (X - C (F w i)))
    (h_continuous_on_4 : ∀ w ∈ Ω, pad_with_N (c w) = ∏ i, (X - C (G w i))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ w ∈ Ω, G w = F w ∘ σ := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, fun _ h => h.elim⟩
  have h_minpoly_sep_2 : ∀ w ∈ Ω, (∏ i, (X - C (F w i))).Separable := fun w hw => hFc w hw ▸ hsep w hw
  have dg_deg_bot_eq : ∀ w ∈ Ω, ∃ σ : Equiv.Perm (Fin d), G w = F w ∘ σ := fun w hw =>
    poly_roots_permutation (h_minpoly_sep_2 w hw) ((hFc w hw).symm.trans (h_continuous_on_4 w hw))
  let U : Equiv.Perm (Fin d) → Set ℂ := fun τ => {w | ∀ᶠ w' in 𝓝 w, w' ∈ Ω → G w' = F w' ∘ τ}
  have hUo : ∀ τ, IsOpen (U τ) := fun τ => isOpen_setOfPred_eventually_nhds
  have hcover : ∀ w ∈ Ω, ∃ τ, w ∈ U τ := by
    intro w hw
    obtain ⟨τ, hτ⟩ := dg_deg_bot_eq w hw
    refine ⟨τ, ?_⟩
    have hinj := separable_polynomial_implies_injective_roots (h_minpoly_sep_2 w hw)
    have h_integrable_9 : ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → ∀ᶠ w' in 𝓝[Ω] w, G w' ≠ F w' ∘ τ' := by
      intro τ' kernel_nonzero
      have hlim : Tendsto (fun w' => G w' - F w' ∘ τ') (𝓝[Ω] w) (𝓝 (G w - F w ∘ τ')) :=
        (hG w hw).sub
          (((continuous_pi fun i => continuous_apply (τ' i)).continuousAt).tendsto.comp (hF w hw))
      have h_measure_bound : G w - F w ∘ τ' ≠ 0 := by
        rw [sub_ne_zero, hτ]
        intro heq
        exact kernel_nonzero (Equiv.ext fun i => hinj (congrFun heq i)).symm
      filter_upwards [hlim.eventually_ne h_measure_bound] with w' hw' heq
      exact hw' (by rw [heq, sub_self])
    have cubic_diophantine_bound_for_helper_fn : ∀ᶠ w' in 𝓝[Ω] w, ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → G w' ≠ F w' ∘ τ' :=
      Filter.eventually_all.2 fun τ' => by
        by_cases h : τ' = τ
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [h_integrable_9 τ' h] with w' hw' _ using hw'
    rw [eventually_nhdsWithin_iff] at cubic_diophantine_bound_for_helper_fn
    filter_upwards [cubic_diophantine_bound_for_helper_fn] with w' hw' h_tau_prime
    obtain ⟨τ', hτ'⟩ := dg_deg_bot_eq w' h_tau_prime
    by_cases h : τ' = τ
    · rw [hτ', h]
    · exact (hw' h_tau_prime τ' h hτ').elim
  have huniq : ∀ w ∈ Ω, ∀ τ τ', w ∈ U τ → w ∈ U τ' → τ = τ' := by
    intro w hw τ τ' h h'
    have hinj := separable_polynomial_implies_injective_roots (h_minpoly_sep_2 w hw)
    exact Equiv.ext fun i => hinj (congrFun ((h.self_of_nhds hw).symm.trans (h'.self_of_nhds hw)) i)
  obtain ⟨τ₀, h_tau0_nonneg⟩ := hcover w₀ hw₀
  refine ⟨τ₀, fun w hw => ?_⟩
  have opaque_X_property_from_group_data : ∀ w ∈ Ω, w ∈ U τ₀ := by
    by_contra ht_result
    push Not at ht_result
    obtain ⟨w₁, hw₁, h_third_6⟩ := ht_result
    obtain ⟨τ₁, hτ₁⟩ := hcover w₁ hw₁
    have kernel_nonzero : τ₁ ≠ τ₀ := fun h => h_third_6 (h ▸ hτ₁)
    have hsub : Ω ⊆ U τ₀ ∪ ⋃ τ ∈ {τ | τ ≠ τ₀}, U τ := by
      intro w hw
      obtain ⟨τ, hτ⟩ := hcover w hw
      by_cases h : τ = τ₀
      · exact Or.inl (h ▸ hτ)
      · exact Or.inr (mem_biUnion h hτ)
    obtain ⟨w, hw, h_disjointness, hwv⟩ := sym_implies (U τ₀) (⋃ τ ∈ {τ | τ ≠ τ₀}, U τ) (hUo τ₀)
      (isOpen_biUnion fun τ _ => hUo τ) hsub ⟨w₀, hw₀, h_tau0_nonneg⟩ ⟨w₁, hw₁, mem_biUnion kernel_nonzero hτ₁⟩
    obtain ⟨τ, hτ, h_w_lt_tau⟩ := mem_iUnion₂.mp hwv
    exact hτ (huniq w hw τ τ₀ h_w_lt_tau h_disjointness)
  exact (opaque_X_property_from_group_data w hw).self_of_nhds hw

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.separable_root_permutation_action
