import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open adelic_structure

private lemma bounded_meromorphic_implies_analytic {g : ℂ → ℂ} (hg : MeromorphicAt g 0) {C : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ C) : ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ g =ᶠ[𝓝[≠] 0] g' := by
  rw [← hg.meromorphicOrderAt_nonneg_iff]
  by_contra h
  have ht := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 h)
  rw [← tendsto_norm_atTop_iff_cobounded] at ht
  obtain ⟨s, hs, hs'⟩ := (hb.and_eventually (ht.eventually (eventually_gt_atTop C))).exists
  exact absurd hs (not_le.2 hs')

private lemma vector_valued_bounded_meromorphic_implies_analytic {n : ℕ} {ζ : ℂ → lifting_data_valuation_ring_axioms n}
    (hζ : ∀ i, MeromorphicAt (fun s => ζ s i) 0) {c : lifting_data_valuation_ring_axioms n} {r : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball c r) :
    ∃ ζ' : ℂ → lifting_data_valuation_ring_axioms n, AnalyticAt ℂ ζ' 0 ∧ ζ =ᶠ[𝓝[≠] 0] ζ' := by
  have hi : ∀ i, ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ (fun s => ζ s i) =ᶠ[𝓝[≠] 0] g' := fun i =>
    bounded_meromorphic_implies_analytic (hζ i) (C := ‖c‖ + r) (hb.mono fun s hs => by
      have h1 : ‖ζ s i‖ ≤ ‖ζ s‖ := norm_le_pi_norm (ζ s) i
      have h2 : ‖ζ s‖ ≤ ‖c‖ + ‖ζ s - c‖ := by
        simpa using norm_add_le c (ζ s - c)
      have h3 : ‖ζ s - c‖ < r := by simpa [dist_eq_norm] using hs
      linarith)
  choose g' hg' h_estimate_2 using hi
  refine ⟨fun s i => g' i s, AnalyticAt.pi hg', ?_⟩
  exact ((Filter.eventually_all.2 h_estimate_2).mono fun s hs => funext hs)

private lemma section_composition_agreement_near_punctured_nbhd (f_is_additive : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] {V : structure_with_polynomial_data X n}
    (hV : V.valid_branch_chart) {O : Set (lifting_data_valuation_ring_axioms n)} {ι : lifting_data_valuation_ring_axioms n → X} (hι : V.local_section O ι) {σ : ℂ → X} {ζ : ℂ → lifting_data_valuation_ring_axioms n}
    (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s)
    (hf : ∃ᶠ s in 𝓝[≠] (0 : ℂ), σ s = ι (ζ s)) : σ =ᶠ[𝓝[≠] 0] ι ∘ ζ := by
  have : T2Space V.Ω := (f_is_additive.mass n X V hV).1.1
  have hloc := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X V hV).2.2.2.1 O ι hι
  obtain ⟨ε, hε, hD⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hσ)
  set D : Set ℂ := ball 0 ε \ {0} with hd_def
  have d_def_x : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hP : ∀ s ∈ D, ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s :=
    fun s hs => hD s hs.1 hs.2
  have h_eval_in_a_3 : D ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin.2 ⟨ball 0 ε, isOpen_ball, mem_ball_self hε, fun x hx => ⟨hx.1, hx.2⟩⟩
  have hdc_2 : IsPreconnected D := by
    have h_zero_locus_prop : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 ε ×ˢ univ) = D := by
      ext s
      constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
        have hn : ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        refine ⟨by simp only [mem_ball, dist_zero_right]; rw [hn]; exact ht.2, fun h0 => ?_⟩
        have k_nonneg : (t : ℂ) * Complex.exp (θ * Complex.I) = 0 := h0
        rw [k_nonneg, norm_zero] at hn
        linarith [ht.1]
      · rintro ⟨hs, hs0⟩
        refine ⟨(‖s‖, Complex.arg s), ⟨⟨norm_pos_iff.2 hs0, by simpa using hs⟩, mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I s
    rw [← h_zero_locus_prop]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn (by fun_prop))
  set u := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' = ι (ζ s')} with hu_def
  set v := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' ≠ ι (ζ s')} with v_def_3
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have frame_derivative_formula : IsOpen v := isOpen_setOfPred_eventually_nhds
  have huv : Disjoint u v := Set.disjoint_left.2 fun s h1 h2 =>
    (h1.and h2).self_of_nhds.2 (h1.and h2).self_of_nhds.1
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s ∈ D, ∀ᶠ s' in 𝓝 s, s' ∈ D := fun s hs => d_def_x.mem_nhds hs
  have sigma_tendsto : ∀ s ∈ D, Tendsto σ (𝓝 s) (𝓝[V.Ω] (σ s)) := fun s hs =>
    tendsto_nhdsWithin_iff.2 ⟨(hP s hs).1.tendsto, (homogeneous_form_eval_diophantine_approximation_main_2 s hs).mono fun s' h => (hP s' h).2.1⟩
  have iota_algebra_map : ∀ s ∈ D, Tendsto (ι ∘ ζ) (𝓝 s) (𝓝[V.Ω] (ι (ζ s))) := fun s hs => by
    have hc : ContinuousAt ι (ζ s) := hι.2.1.continuousAt (hι.1.mem_nhds (hP s hs).2.2.2.1)
    refine tendsto_nhdsWithin_iff.2 ⟨(hc.comp (hP s hs).2.2.2.2).tendsto, (homogeneous_form_eval_diophantine_approximation_main_2 s hs).mono fun s' h => ?_⟩
    exact (hι.2.2 _ (hP s' h).2.2.2.1).1
  have hcover : D ⊆ u ∪ v := by
    intro s hs
    by_cases he : σ s = ι (ζ s)
    · left
      have ht := sigma_tendsto s hs
      rw [he] at ht
      filter_upwards [ht.eventually (hloc (ζ s) (hP s hs).2.2.2.1), homogeneous_form_eval_diophantine_approximation_main_2 s hs] with s' h1 h2
      rw [← (hP s' h2).2.2.1]
      exact h1.symm
    · right
      have ha : σ s ∈ V.Ω := (hP s hs).2.1
      have hb : ι (ζ s) ∈ V.Ω := (hι.2.2 _ (hP s hs).2.2.2.1).1
      have kernel_nonzero : (⟨σ s, ha⟩ : V.Ω) ≠ ⟨ι (ζ s), hb⟩ := fun h => he (congrArg Subtype.val h)
      have hd := disjoint_nhds_nhds.2 kernel_nonzero
      rw [← Filter.disjoint_map Subtype.val_injective, map_nhds_subtype_val, map_nhds_subtype_val] at hd
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hd
      filter_upwards [sigma_tendsto s hs hA, iota_algebra_map s hs hB] with s' h1 h2 h
      exact Set.disjoint_left.1 hAB h1 (by rw [h]; exact h2)
  obtain ⟨s₀, h_le_s0, eventually_exists⟩ := (hf.and_eventually h_eval_in_a_3).exists
  have h_aeval_ne_zero_12 : s₀ ∈ u := by
    rcases hcover eventually_exists with h | h
    · exact h
    · exact absurd h_le_s0 h.self_of_nhds
  have hsub := hdc_2.subset_left_of_subset_union hu frame_derivative_formula huv hcover ⟨s₀, eventually_exists, h_aeval_ne_zero_12⟩
  filter_upwards [h_eval_in_a_3] with s hs using (hsub hs).self_of_nhds

private lemma product_of_holomorphic_functions_nonvanishing (f_is_additive : entropy_admissibility) {n N : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n}
    (hU : U.connected_branch_chart) {k : Fin N → X → ℂ} (hk : ∀ γ, U.polynomial_growth_holomorphic (k γ)) (kernel_nonzero : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0) :
    U.polynomial_growth_holomorphic (fun x => ∏ γ, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ, k γ x ≠ 0 := by
  have hml := f_is_additive.weakly_differentiable_of_norm_bounded n X U hU.1
  have group_action_jet_smoothness := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  suffices h : ∀ s : Finset (Fin N), U.polynomial_growth_holomorphic (fun x => ∏ γ ∈ s, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ ∈ s, k γ x ≠ 0 from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hU.2.nonempty
    refine ⟨?_, x, hx, by simp⟩
    have h1 := hml.1 1
    simp only [map_one] at h1
    simpa using h1
  | insert a s ha ih =>
    obtain ⟨hP, x₀, hx₀, h_bound_100⟩ := ih
    simp only [Finset.prod_insert ha]
    refine ⟨(hml.2.1 _ _ (hk a) hP).2, ?_⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (group_action_jet_smoothness.2.2.2.2.2.2.1 hU.2.isPreconnected (k a) (hk a).1 (kernel_nonzero a)).1 hx₀
    have hPc := group_action_jet_smoothness.2.2.2.2.2.1 _ hP.1 x₀ hx₀
    rw [mem_closure_iff_nhdsWithin_neBot] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | k a x ≠ 0}] x₀, x ∈ {x ∈ U.Ω | k a x ≠ 0} ∧ ∏ γ ∈ s, k γ x ≠ 0 :=
      Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_mono _ (fun x hx => hx.1) (hPc.eventually (eventually_ne_nhds h_bound_100)))
    obtain ⟨x, ⟨hxU, hxk⟩, hxP⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
    exact ⟨x, hxU, mul_ne_zero hxk hxP⟩

theorem opaque_prop_implication_e : prop_implication_e_monodromy_covering_lifts := by
  intro f_is_additive admissible_axioms_2 n N X _ U T hU hT
  have hS : U.valid_branch_chart := hU.1
  have hch : ∀ γ, ∃ h, U.polynomial_growth_holomorphic h ∧ (T γ).V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧
      ∀ i, ∃ f, U.polynomial_growth_holomorphic f ∧ ∀ x ∈ (T γ).V.Ω, (T γ).V.p x i * h x = f x := fun γ => (hT.1 γ).1.2.2.1
  choose k final_assembly_result h_ae_ratio hkf using hch
  choose f hfm hfe using hkf
  have k_ne_m : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hT.1 γ).1.2.1
    rw [h_ae_ratio γ] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨infimum_related_value, kernel_nonzero⟩ := product_of_holomorphic_functions_nonvanishing f_is_additive hU final_assembly_result k_ne_m
  refine ⟨fun x => ∏ γ, k γ x, infimum_related_value, kernel_nonzero, fun σ hσ hfr => ?_⟩
  have h_intro_b := (admissible_axioms_2 n X U hS).1 σ hσ
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ γ, k γ (σ s) ≠ 0 := by
    rcases (h_intro_b.1 _ infimum_related_value).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨s, hs, hs'⟩ := (hfr.and_eventually h).exists
      exact absurd hs' hs
    · exact h
  have opaque_X_property_from_group_data : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ γ, σ s ∈ (T γ).V.Ω := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, hσ.1] with s hs hs'
    refine ⟨hs'.1, hs'.2, fun γ => ?_⟩
    rw [h_ae_ratio γ]
    exact ⟨hs'.2, Finset.prod_ne_zero_iff.1 hs γ (Finset.mem_univ γ)⟩
  obtain ⟨γ, delta_neighborhood⟩ : ∃ γ, ∃ᶠ s in 𝓝[≠] (0 : ℂ),
      (T γ).V.p (σ s) ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p (σ s)) = σ s := by
    by_contra hno
    rw [not_exists] at hno
    have cubic_diophantine_bound_for_helper_fn := Filter.eventually_all.2 fun γ => Filter.not_frequently.1 (hno γ)
    obtain ⟨s, hs, hs'⟩ := (opaque_X_property_from_group_data.and cubic_diophantine_bound_for_helper_fn).exists
    obtain ⟨γ, hγ⟩ := hT.2 (σ s) hs.2.1 hs.2.2
    exact hs' γ hγ
  set W := (T γ).V with h_span
  have hW : W.valid_branch_chart := (hT.1 γ).1.1
  have hr : 0 < (T γ).r := (hT.1 γ).2.1
  have h_meromorphic_on : ∀ i, MeromorphicAt (fun s => W.p (σ s) i) 0 := fun i => by
    refine ((h_intro_b.1 _ (hfm γ i)).div (h_intro_b.1 _ (final_assembly_result γ))).congr ?_
    filter_upwards [opaque_X_property_from_group_data] with s hs
    have transition_matrix_existence : k γ (σ s) ≠ 0 := by
      have := hs.2.2 γ
      rw [h_ae_ratio γ] at this
      exact this.2
    simp only [Pi.div_apply, Function.comp_apply]
    rw [← hfe γ i _ (hs.2.2 γ), mul_div_cancel_right₀ _ transition_matrix_existence]
  obtain ⟨ζ, hζ, closure_eq_2⟩ := vector_valued_bounded_meromorphic_implies_analytic h_meromorphic_on (delta_neighborhood.mono fun s hs => hs.1)
  have h_frequently : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (ζ s) = σ s :=
    (delta_neighborhood.and_eventually closure_eq_2).mono fun s hs => by rw [← hs.2]; exact hs.1
  have zeta_nonneg : ζ 0 ∈ closedBall (T γ).c (T γ).r :=
    isClosed_closedBall.mem_of_frequently_of_tendsto (h_frequently.mono fun s hs => ball_subset_closedBall hs.1)
      (hζ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h_zeta_in_ball : ζ 0 ∈ ball (T γ).c (2 * (T γ).r) := closedBall_subset_ball (by linarith) zeta_nonneg
  have box_extension_bound : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (2 * (T γ).r) ∧ ContinuousAt ζ s :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hζ.continuousAt.eventually_mem (isOpen_ball.mem_nhds h_zeta_in_ball)).and
        (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt))
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ W.Ω ∧ W.p (σ s) = ζ s ∧ ζ s ∈ (T γ).image_subring ∧
      ContinuousAt ζ s := by
    filter_upwards [opaque_X_property_from_group_data, closure_eq_2, box_extension_bound] with s hs orthogonal_bracket_yields_scalar hsn
    refine ⟨hs.1, hs.2.2 γ, orthogonal_bracket_yields_scalar, ⟨hsn.1, ?_⟩, hsn.2⟩
    rw [← orthogonal_bracket_yields_scalar]
    exact hW.2.1 _ (hs.2.2 γ)
  refine ⟨γ, ζ, ⟨hζ, h_zeta_in_ball, cubic_diophantine_bound_for_helper_fn.mono fun s hs => hs.2.2.2.1⟩, zeta_nonneg, ?_⟩
  exact section_composition_agreement_near_punctured_nbhd f_is_additive hW (hT.1 γ).2.2 cubic_diophantine_bound_for_helper_fn (h_frequently.mono fun s hs => hs.2.symm)

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
