import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

private theorem connected_components_count_root_continuation_monodromy {ι : Type} [Fintype ι] (S : Set (ℂ × ℂ)) (D : ι → Set ℂ)
    (g : ι → ℂ → ℂ × ℂ) (hD : ∀ i, IsConnected (D i)) (hg : ∀ i, ContinuousOn (g i) (D i))
    (hmaps : ∀ i, MapsTo (g i) (D i) S) (hsurj : ∀ z ∈ S, ∃ i, z ∈ g i '' D i)
    (hdisj : ∀ i j, ∀ z ∈ g i '' D i, z ∈ g j '' D j → i = j)
    (hopen : ∀ i, ∀ z ∈ g i '' D i, ∃ M ∈ 𝓝 z, S ∩ M ⊆ g i '' D i) :
    Nat.card (ConnectedComponents S) = Fintype.card ι := by
  classical
  set A : ι → Set S := fun i => Subtype.val ⁻¹' (g i '' D i) with hA
  have h_aeval_bound : ∀ i, Subtype.val '' A i = g i '' D i := fun i => by
    rw [hA, Subtype.image_preimage_coe]
    exact inter_eq_right.2 ((hmaps i).image_subset)
  have h_preconnected : ∀ i, IsPreconnected (A i) := fun i => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, h_aeval_bound]
    exact (hD i).isPreconnected.image _ (hg i)
  have hAopen : ∀ i, IsOpen (A i) := fun i => by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨M, hM, bounded_lie_approx⟩ := hopen i z hz
    rw [mem_nhds_subtype]
    exact ⟨M, hM, fun w hw => bounded_lie_approx ⟨w.2, hw⟩⟩
  have hcover : ∀ z : S, ∃ i, z ∈ A i := fun z => hsurj z z.2
  have h_is_closed_support_2 : ∀ i, IsClosed (A i) := fun i => by
    have hcompl : (A i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), A j := by
      ext z
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := hcover z
        exact ⟨j, fun h => hz (h ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hz
        exact hji (hdisj j i z hj hz)
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_biUnion fun j _ => hAopen j
  have kernel_nonzero : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨s, hs⟩ := (hD i).nonempty
    exact ⟨⟨g i s, hmaps i hs⟩, mem_image_of_mem _ hs⟩
  choose a ha using kernel_nonzero
  let φ : ι → ConnectedComponents S := fun i => ConnectedComponents.mk (a i)
  have hbij : Function.Bijective φ := by
    constructor
    · intro i j hij
      have hcc := ConnectedComponents.coe_eq_coe.1 hij
      have h1 : a j ∈ connectedComponent (a i) := hcc ▸ mem_connectedComponent
      exact hdisj i j _ ((IsClopen.connectedComponent_subset ⟨h_is_closed_support_2 i, hAopen i⟩ (ha i)) h1) (ha j)
    · intro c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := hcover z
      exact ⟨i, ConnectedComponents.coe_eq_coe.2
        (connectedComponent_eq ((h_preconnected i).subset_connectedComponent (ha i) hi))⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]

private theorem separable_root_local_uniqueness (hP : gram_and_fibre_conditions) {k d : ℕ} (hk : 0 < k) (u : integral_data k d) {z : ℂ × ℂ}
    (hsep : (u.F z.1).Separable) (bounded_integral_power_and_root : (u.F z.1).IsRoot z.2) :
    ∃ M ∈ 𝓝 z, ∀ w ∈ M, ∀ w' ∈ M, w.1 = w'.1 → (u.F w.1).IsRoot w.2 → (u.F w'.1).IsRoot w'.2 → w = w' := by
  obtain ⟨hcov, -, -⟩ := hP k d hk
  let E := {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let z0 : E := ⟨((u, z.1), z.2), bounded_integral_power_and_root⟩
  obtain ⟨e, he, hfe⟩ := hcov.isLocalHomeomorphOn z0 hsep
  obtain ⟨V, hV, h_diff_on_entries⟩ := isOpen_induced_iff.1 e.open_source
  let ι : ℂ × ℂ → (integral_data k d × ℂ) × ℂ := fun w => ((u, w.1), w.2)
  have hι : Continuous ι := by fun_prop
  have norm_nonneg_z : ι z ∈ V := by
    have : z0 ∈ Subtype.val ⁻¹' V := h_diff_on_entries ▸ he
    exact this
  refine ⟨ι ⁻¹' V, hι.continuousAt.preimage_mem_nhds (hV.mem_nhds norm_nonneg_z), ?_⟩
  intro w hw w' hw' h1 hr hr'
  have hw0 : (⟨ι w, hr⟩ : E) ∈ e.source := by rw [← h_diff_on_entries]; exact hw
  have h_weighted_hom : (⟨ι w', hr'⟩ : E) ∈ e.source := by rw [← h_diff_on_entries]; exact hw'
  have heq := e.injOn hw0 h_weighted_hom (by rw [← hfe]; simp [ι, h1])
  exact Prod.ext h1 (congrArg (fun x : E => x.1.2) heq)

private theorem power_preimage_connected {e : ℕ} {ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) : IsConnected (punctured_disk e ρ) := by
  have h_set_eq_singleton : punctured_disk e ρ = Complex.exp '' {z : ℂ | z.re < Real.log ρ / e} := by
    ext s
    constructor
    · rintro ⟨hs, h_lt_rho⟩
      refine ⟨Complex.log s, ?_, Complex.exp_log hs⟩
      have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs
      show (Complex.log s).re < _
      rw [Complex.log_re]
      rw [lt_div_iff₀ (by exact_mod_cast he), mul_comm, ← Real.log_pow]
      exact Real.log_lt_log (pow_pos hpos e) h_lt_rho
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.lt_log_iff_exp_lt hρ]
      have := (lt_div_iff₀ (by exact_mod_cast he : (0 : ℝ) < e)).1 hz
      linarith
  rw [h_set_eq_singleton]
  exact ((convex_halfSpace_re_lt _).isConnected ⟨((Real.log ρ / e - 1 : ℝ) : ℂ), by simp⟩).image _
    Complex.continuous_exp.continuousOn

private theorem power_preimage_open (e : ℕ) (ρ : ℝ) : IsOpen (punctured_disk e ρ) := by
  show IsOpen ({s : ℂ | s ≠ 0} ∩ {s : ℂ | ‖s‖ ^ e < ρ})
  exact isOpen_ne.inter (isOpen_lt (by fun_prop) continuous_const)

private theorem power_map_neighborhood_bound (b : ℂ) {e : ℕ} {s : ℂ} (he : 0 < e) (hs : s ≠ 0) :
    𝓝 (b + s ^ e) ≤ map (fun t => b + t ^ e) (𝓝 s) := by
  have h := (hasStrictDerivAt_pow e s).const_add b
  exact (h.map_nhds_eq (mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hs))).ge

private theorem power_map_in_punctured_ball (b : ℂ) {e : ℕ} {ρ : ℝ} {s : ℂ} (hs : s ∈ punctured_disk e ρ) : b + s ^ e ∈ ball b ρ \ {b} := by
  refine ⟨?_, fun h => pow_ne_zero e hs.1 ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
    exact hs.2
  · simpa using h

private theorem branch_components_count (hP : gram_and_fibre_conditions) {k d : ℕ} (hk : 0 < k) (u : integral_data k d) (b : ℂ) {ρ : ℝ}
    {ι : Type} [Fintype ι] (e : ι → ℕ) (Y : ι → ℂ → ℂ) (he : ∀ i, 0 < e i) (hρ : 0 < ρ)
    (hsep : ∀ T ∈ ball b ρ \ {b}, (u.F T).Separable) (hY : ∀ i, ContinuousOn (Y i) (punctured_disk (e i) ρ))
    (bounded_integral_power_and_root : ∀ i, ∀ s ∈ punctured_disk (e i) ρ, (u.F (b + s ^ e i)).IsRoot (Y i s))
    (hsurj : ∀ T ∈ ball b ρ \ {b}, ∀ y, (u.F T).IsRoot y →
      ∃ i, ∃ s ∈ punctured_disk (e i) ρ, b + s ^ e i = T ∧ Y i s = y)
    (hinj : ∀ i j, ∀ s ∈ punctured_disk (e i) ρ, ∀ t ∈ punctured_disk (e j) ρ, b + s ^ e i = b + t ^ e j → Y i s = Y j t →
      i = j) :
    Nat.card (ConnectedComponents (u.def_X (ball b ρ \ {b}))) = Fintype.card ι := by
  have hT : ∀ i, ∀ s ∈ punctured_disk (e i) ρ, b + s ^ e i ∈ ball b ρ \ {b} := fun i s hs => power_map_in_punctured_ball b hs
  let g : ι → ℂ → ℂ × ℂ := fun i s => (b + s ^ e i, Y i s)
  have hmaps : ∀ i, MapsTo (g i) (punctured_disk (e i) ρ) (u.def_X (ball b ρ \ {b})) := fun i s hs =>
    ⟨hT i s hs, hsep _ (hT i s hs), bounded_integral_power_and_root i s hs⟩
  refine connected_components_count_root_continuation_monodromy _ (fun i => punctured_disk (e i) ρ) g
    (fun i => power_preimage_connected (he i) hρ)
    (fun i => (continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)) hmaps ?_ ?_ ?_
  · rintro ⟨T, y⟩ ⟨h_t_upper, -, hy⟩
    obtain ⟨i, s, hs, rfl, rfl⟩ := hsurj T h_t_upper y hy
    exact ⟨i, s, hs, rfl⟩
  · rintro i j z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact (hinj j i t ht s hs (congrArg Prod.fst hst) (congrArg Prod.snd hst)).symm
  · rintro i z ⟨s, hs, rfl⟩
    obtain ⟨-, h_maps_second, h_maps_component⟩ := hmaps i hs
    obtain ⟨M0, omega1_relation, h_m0_exists⟩ := separable_root_local_uniqueness hP hk u h_maps_second h_maps_component
    have alg_elem_in_bot_over_alg_closed : ContinuousAt (g i) s :=
      ((continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)).continuousAt
        ((power_preimage_open _ _).mem_nhds hs)
    have hW : punctured_disk (e i) ρ ∩ g i ⁻¹' M0 ∈ 𝓝 s :=
      inter_mem ((power_preimage_open _ _).mem_nhds hs) (alg_elem_in_bot_over_alg_closed.preimage_mem_nhds omega1_relation)
    have h_image_in_nhds : (fun t => b + t ^ e i) '' (punctured_disk (e i) ρ ∩ g i ⁻¹' M0) ∈ 𝓝 (b + s ^ e i) :=
      power_map_neighborhood_bound b (he i) hs.1 (image_mem_map hW)
    refine ⟨M0 ∩ Prod.fst ⁻¹' ((fun t => b + t ^ e i) '' (punctured_disk (e i) ρ ∩ g i ⁻¹' M0)),
      inter_mem omega1_relation (continuous_fst.continuousAt.preimage_mem_nhds h_image_in_nhds), ?_⟩
    rintro w ⟨⟨-, -, hw⟩, h_bound_result_3, ⟨t, ⟨ht, h_tm_bound⟩, hwt⟩⟩
    refine ⟨t, ht, (h_m0_exists _ h_tm_bound w h_bound_result_3 hwt (hmaps i ht).2.2 hw)⟩

theorem main_result_219 : box_twist_length_and_covering_imply_fiber_count_bound := by
  intro hL hP k d u X _ C f l β e σ r hk hC hE hf hbij b
  have hr : 0 < r := hE.1
  obtain ⟨hmonic, hfin, -, -, -⟩ := (hP k d hk).2.2 u
  have last_component_3 : ∀ x T, x ∈ C.Ω → C.p x 0 = T → x ∈ C.fiber_of_p (fun _ => T) := fun x T hx hT =>
    ⟨hx, funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hT⟩
  have h_is_root_iff_mem : ∀ T y, (u.F T).IsRoot y ↔ y ∈ (u.F T).rootSet ℂ := fun T y => by
    simp [mem_rootSet, (hmonic T).1.ne_zero, IsRoot.def]
  have ht_result : ({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.fiber_of_p fun _ => T) ((u.F T).rootSet ℂ)}).Finite :=
    hfin.union (Filter.eventually_cofinite.1 hbij)
  have morphism_evaluation_at_points : ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r).Subsingleton := by
    rintro c ⟨hc, hcb⟩ c' ⟨hc', c_norm_bound⟩
    by_contra kernel_nonzero
    have h2 := (hE.2.1 c hc).2 c' hc' (fun h => kernel_nonzero h.symm)
    rw [mem_ball, dist_eq_norm] at hcb c_norm_bound
    have h3 : ‖c' - c‖ ≤ ‖c' - b‖ + ‖c - b‖ := by
      rw [show c' - c = (c' - b) - (c - b) by ring]
      exact norm_sub_le _ _
    linarith
  set K := (({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.fiber_of_p fun _ => T) ((u.F T).rootSet ℂ)}) ∪
    ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r)) \ {b}
  have hKf : K.Finite := Set.Finite.subset (ht_result.union morphism_evaluation_at_points.finite) sdiff_subset
  obtain ⟨ε, hε, lebesgue_cover⟩ := Metric.isOpen_iff.1 hKf.isClosed.isOpen_compl b (fun h => h.2 rfl)
  have rho_pos : 0 < min ε r := lt_min hε hr
  have cone_satisfaction : ∀ T ∈ ball b (min ε r) \ {b}, (u.F T).Separable ∧
      BijOn f (C.fiber_of_p fun _ => T) ((u.F T).rootSet ℂ) ∧ MvPolynomial.eval (fun _ => T) C.Δ ≠ 0 := by
    rintro T ⟨h_t_upper, type_nonempty⟩
    have hTK : T ∉ K := lebesgue_cover (ball_subset_ball (min_le_left _ _) h_t_upper)
    have h_symplectic_invariance : T ∈ ball b r := ball_subset_ball (min_le_right _ _) h_t_upper
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inl h), type_nonempty⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inr h), type_nonempty⟩
    · intro h
      exact hTK ⟨Or.inr ⟨h, h_symplectic_invariance⟩, type_nonempty⟩
  unfold integral_data.local_component_count
  split_ifs with hb
  · filter_upwards [Ioo_mem_nhdsGT rho_pos] with r' hr'
    have r_eq_m_half : r' < r := lt_of_lt_of_le hr'.2 (min_le_right _ _)
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have hdisc : ∀ i : Fin l, punctured_disk (e i) r' ⊆ punctured_disk (e i) r := fun i s hs => ⟨hs.1, hs.2.trans r_eq_m_half⟩
    have multi_index_state_construction : ∀ i : Fin l, β i = some b → ∀ s ∈ punctured_disk (e i) r,
        σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = b + s ^ e i := fun i hi s hs => by
      have h := (hE.2.2.1 i).2.2.2 s hs
      rw [hi] at h
      exact h
    rw [← Fintype.card_subtype]
    refine branch_components_count hP hk u b (ι := {i // β i = some b}) (fun i => e i.1)
      (fun i s => f (σ i.1 s)) (fun i => (hE.2.2.1 i.1).1) hr'.1 (fun T hT => (cone_satisfaction T (hsub T hT)).1)
      ?_ ?_ ?_ ?_
    · intro i
      exact hf.comp ((hE.2.2.1 i.1).2.2.1.mono (hdisc i.1))
        (fun s hs => ((hE.2.2.1 i.1).2.2.2 s (hdisc i.1 hs)).1)
    · rintro ⟨i, hi⟩ s hs
      obtain ⟨hx, hpx⟩ := multi_index_state_construction i hi s (hdisc i hs)
      exact (h_is_root_iff_mem _ _).2 ((cone_satisfaction _ (hsub _ (power_map_in_punctured_ball b hs))).2.1.mapsTo (last_component_3 _ _ hx hpx))
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (cone_satisfaction T (hsub T hT)).2.1.surjOn ((h_is_root_iff_mem _ _).1 hy)
      have hpx : C.p x 0 = T := by rw [show C.p x = fun _ => T from hx.2]
      have h_symplectic_invariance : ‖T - b‖ < r := by rw [← dist_eq_norm]; exact lt_trans hT.1 r_eq_m_half
      obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := hE.2.2.2 x hx.1 (Or.inr ⟨b, hb, by rw [hpx]; exact h_symplectic_invariance⟩)
      have hpi := ((hE.2.2.1 i).2.2.2 s hs).2
      rw [hσ, hpx] at hpi
      have hβ : β i = some b := by
        cases main_hypothesis_chain_two_unconditional : β i with
        | none =>
          exfalso
          rw [main_hypothesis_chain_two_unconditional] at hpi
          simp only [branch_map, Option.elim] at hpi
          have hsn : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
          have h1 : r⁻¹ < ‖T‖ := by
            rw [hpi, norm_inv, norm_pow]
            exact (inv_lt_inv₀ hr hsn).2 hs.2
          have h2 := (hE.2.1 b hb).1
          have h3 : ‖T‖ ≤ ‖b‖ + ‖T - b‖ := by
            calc ‖T‖ = ‖b + (T - b)‖ := by rw [add_sub_cancel]
              _ ≤ _ := norm_add_le _ _
          linarith
        | some b' =>
          by_contra kernel_nonzero
          have h_b_prime_ne_zero : b' ≠ b := fun h => kernel_nonzero (h ▸ rfl)
          have h2 := (hE.2.1 b hb).2 b' ((hE.2.2.1 i).2.1 b' main_hypothesis_chain_two_unconditional) h_b_prime_ne_zero
          rw [main_hypothesis_chain_two_unconditional] at hpi
          simp only [branch_map, Option.elim] at hpi
          have h3 : ‖T - b'‖ < r := by
            rw [hpi, add_sub_cancel_left, norm_pow]
            exact hs.2
          have h4 : ‖b' - b‖ ≤ ‖T - b‖ + ‖T - b'‖ := by
            rw [show b' - b = (T - b) - (T - b') by ring]
            exact norm_sub_le _ _
          linarith
      rw [hβ] at hpi
      simp only [branch_map, Option.elim] at hpi
      refine ⟨⟨i, hβ⟩, s, ⟨hs.1, ?_⟩, hpi.symm, by simp [hσ]⟩
      have h := hT.1
      rw [mem_ball, dist_eq_norm, hpi, add_sub_cancel_left, norm_pow] at h
      exact h
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ s hs t ht hst h_eq_12
      obtain ⟨hx, hpx⟩ := multi_index_state_construction i hi s (hdisc i hs)
      obtain ⟨hx', h_state⟩ := multi_index_state_construction j hj t (hdisc j ht)
      have hT := power_map_in_punctured_ball b hs
      have hxx := (cone_satisfaction _ (hsub _ hT)).2.1.injOn (last_component_3 _ _ hx hpx) (last_component_3 _ _ hx' (h_state.trans hst.symm)) h_eq_12
      have h_symplectic_invariance : ‖C.p (σ i s) 0 - b‖ < r := by
        rw [hpx, add_sub_cancel_left, norm_pow]
        exact hs.2.trans r_eq_m_half
      obtain ⟨z, -, huniq⟩ := hE.2.2.2 (σ i s) hx (Or.inr ⟨b, hb, h_symplectic_invariance⟩)
      have h1 := huniq (i, s) ⟨hdisc i hs, rfl⟩
      have h2 := huniq (j, t) ⟨hdisc j ht, hxx.symm⟩
      exact Subtype.ext (congrArg Prod.fst (h2.trans h1.symm)).symm
  · obtain ⟨-, -, h_lintegral_tsum, -⟩ := hL.lintegral_tsum_ite_eq_change_of_vars 1 X C hC
    set O : Set (Fin 1 → ℂ) := (fun ξ => ξ 0) ⁻¹' ball b (min ε r)
    have is_open_union : IsOpen O := isOpen_ball.preimage (continuous_apply 0)
    have convex_o : Convex ℝ O := (convex_ball b (min ε r)).is_linear_preimage
      (f := fun ξ : Fin 1 → ℂ => ξ 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have h_discriminant_nonzero : ∀ ξ ∈ O, MvPolynomial.eval ξ C.Δ ≠ 0 := by
      intro ξ hξ
      rw [show ξ = fun _ => ξ 0 from funext fun j => by rw [Fin.fin_one_eq_zero j]]
      by_cases h : ξ 0 = b
      · rw [h]
        exact hb
      · exact (cone_satisfaction _ ⟨hξ, h⟩).2.2
    obtain ⟨τ, hτ, h_result_35⟩ := h_lintegral_tsum O is_open_union convex_o h_discriminant_nonzero
    have valuation_subring_integral_2 : b + ((min ε r / 2 : ℝ) : ℂ) ∈ ball b (min ε r) \ {b} := by
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero] at h
        linarith
    have total_coeff_degree : C.degree_2 = k := by
      have hcomp := (cone_satisfaction _ valuation_subring_integral_2).2.1.comp (h_result_35 _ (show (fun _ : Fin 1 => _) ∈ O from valuation_subring_integral_2.1))
      have h := Nat.card_congr (Set.BijOn.equiv _ hcomp)
      rw [Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card] at h
      rw [h, card_rootSet_eq_natDegree (cone_satisfaction _ valuation_subring_integral_2).1 (IsAlgClosed.splits _), (hmonic _).2]
    filter_upwards [Ioo_mem_nhdsGT rho_pos] with r' hr'
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have h_ball_exists : ∀ s ∈ punctured_disk 1 r', (fun _ : Fin 1 => b + s ^ 1) ∈ O := fun s hs =>
      (hsub _ (power_map_in_punctured_ball b hs)).1
    refine (branch_components_count hP hk u b (fun _ => 1) (fun i s => f (τ i fun _ => b + s ^ 1))
      (fun _ => one_pos) hr'.1 (fun T hT => (cone_satisfaction T (hsub T hT)).1) ?_ ?_ ?_ ?_).trans
      (by rw [Fintype.card_fin, total_coeff_degree])
    · intro i
      exact hf.comp ((hτ i).2.1.comp (by fun_prop : Continuous fun s : ℂ => fun _ : Fin 1 => b + s ^ 1).continuousOn
        h_ball_exists) (fun s hs => ((hτ i).2.2 _ (h_ball_exists s hs)).1)
    · intro i s hs
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ (h_ball_exists s hs)
      exact (h_is_root_iff_mem _ _).2 ((cone_satisfaction _ (hsub _ (power_map_in_punctured_ball b hs))).2.1.mapsTo ⟨hx, hpx⟩)
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (cone_satisfaction T (hsub T hT)).2.1.surjOn ((h_is_root_iff_mem _ _).1 hy)
      obtain ⟨i, -, rfl⟩ := (h_result_35 _ (show (fun _ : Fin 1 => T) ∈ O from (hsub T hT).1)).surjOn hx
      have hs : T - b ∈ punctured_disk 1 r' := ⟨sub_ne_zero.2 hT.2, by rw [pow_one, ← dist_eq_norm]; exact hT.1⟩
      refine ⟨i, T - b, hs, by ring, ?_⟩
      show f (τ i fun _ => b + (T - b) ^ 1) = f (τ i fun _ => T)
      rw [pow_one, add_sub_cancel]
    · intro i j s hs t ht hst h_eq_12
      have hξ := h_ball_exists s hs
      have height_one_spectrum_of_maximal : (fun _ : Fin 1 => b + t ^ 1) = fun _ => b + s ^ 1 := funext fun _ => hst.symm
      change f (τ i fun _ => b + s ^ 1) = f (τ j fun _ => b + t ^ 1) at h_eq_12
      rw [height_one_spectrum_of_maximal] at h_eq_12
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ hξ
      obtain ⟨hx', h_state⟩ := (hτ j).2.2 _ hξ
      have hxx := (cone_satisfaction _ (hsub _ (power_map_in_punctured_ball b hs))).2.1.injOn ⟨hx, hpx⟩ ⟨hx', h_state⟩ h_eq_12
      exact (h_result_35 _ hξ).injOn (mem_univ i) (mem_univ j) hxx

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
