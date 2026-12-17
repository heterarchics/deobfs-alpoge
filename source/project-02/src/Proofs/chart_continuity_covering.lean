import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

private lemma preimage_of_compact_is_compact_under_covering_map {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] {f : E → B} {s : Set B}
    (hf : IsCoveringMapOn f s) (hc : Continuous f) (hfin : ∀ x ∈ s, (f ⁻¹' {x}).Finite) {D : Set B}
    (hD : IsCompact D) (hDs : D ⊆ s) : IsCompact (f ⁻¹' D) := by
  have key : ∀ x ∈ D, ∃ N ∈ 𝓝 x, IsCompact (f ⁻¹' N) := by
    intro x hx
    obtain ⟨-, U, hxU, hUo, -, H, hH⟩ := hf x (hDs hx)
    obtain ⟨N, hN, h_param_bound_4, h_n_ne_zero⟩ := local_compact_nhds (hUo.mem_nhds hxU)
    refine ⟨N, hN, ?_⟩
    have : Finite (f ⁻¹' {x}) := (hfin x (hDs hx)).to_subtype
    have h_coeff_bind : IsCompact (Subtype.val ⁻¹' N : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 h_param_bound_4]
      exact h_n_ne_zero
    have hcomp : IsCompact (Subtype.val '' (H.symm '' ((Subtype.val ⁻¹' N : Set U) ×ˢ univ))) :=
      ((h_coeff_bind.prod isCompact_univ).image H.symm.continuous).image continuous_subtype_val
    convert hcomp using 1
    ext e
    constructor
    · intro he
      have heU : e ∈ f ⁻¹' U := h_param_bound_4 he
      refine ⟨⟨e, heU⟩, ⟨H ⟨e, heU⟩, ⟨?_, mem_univ _⟩, H.symm_apply_apply _⟩, rfl⟩
      show ((H ⟨e, heU⟩).1 : B) ∈ N
      rw [hH]
      exact he
    · rintro ⟨e', ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
      have h := hH (H.symm q)
      rw [H.apply_symm_apply] at h
      show f (H.symm q : E) ∈ N
      rw [← h]
      exact hq
  choose! N hN h_n_ne_zero using key
  obtain ⟨t, h_theta_zero, hcover⟩ := hD.elim_nhds_subcover N hN
  have hc' : IsCompact (⋃ x ∈ t, f ⁻¹' N x) := t.isCompact_biUnion fun x hx => h_n_ne_zero x (h_theta_zero x hx)
  refine hc'.of_isClosed_subset (hD.isClosed.preimage hc) ?_
  intro e he
  simpa using hcover he

private lemma bounded_real_function_on_chart_domain {Y : Type} [TopologicalSpace Y] {C : structure_with_polynomial_data Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hC : C.valid_branch_chart)
    (hp : ContinuousOn C.p C.Ω) (h_log_bound_14 : C.chart_parametrization_condition β e σ r) {φ : Y → ℝ} (hφ : ContinuousOn φ C.Ω)
    (hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ i s)| ≤ c) : ∃ M, ∀ y ∈ C.Ω, φ y ≤ M := by
  unfold structure_with_polynomial_data.chart_parametrization_condition at h_log_bound_14
  obtain ⟨hr, hroots, hσ, hcov⟩ := h_log_bound_14
  have hδ : ∀ i, ∃ δ > (0 : ℝ), ∃ c, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → |φ (σ i s)| ≤ c := by
    intro i
    obtain ⟨c, hc⟩ := hb i
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 hc
    exact ⟨δ, hδ, c, fun s hs hsδ => h ⟨mem_ball_zero_iff.2 hsδ, hs⟩⟩
  choose δ h_delta_4 c hc using hδ
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r := eventually_of_mem (Ioo_mem_nhdsGT hr) fun _ h => h.2
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ < δ i ^ e i :=
    Filter.eventually_all.2 fun i =>
      eventually_of_mem (Ioo_mem_nhdsGT (pow_pos (h_delta_4 i) _)) fun _ h => h.2
  obtain ⟨ρ, h_delta_bound_3, hρr, h_delta_le_rho_delta⟩ := ((eventually_mem_nhdsWithin).and (h1.and h2)).exists
  have h_delta_bound_3 : (0 : ℝ) < ρ := h_delta_bound_3
  set D : Set (lifting_data_valuation_ring_axioms 1) :=
    {ξ | ‖ξ 0‖ ≤ ρ⁻¹ ∧ ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖} with hD
  have hdc_2 : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({ξ : lifting_data_valuation_ring_axioms 1 | ‖ξ 0‖ ≤ ρ⁻¹} ∩
        {ξ | ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖})
      refine (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_norm.comp ((continuous_apply 0).sub continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : lifting_data_valuation_ring_axioms 1)) (r := ρ⁻¹)).subset fun ξ hξ => ?_
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 h_delta_bound_3.le)).2 fun j => ?_
      rw [Subsingleton.elim j 0]
      exact hξ.1
  have hDs : D ⊆ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0} := by
    intro ξ hξ h0
    have neg_varpi_le_xi : ξ = fun _ => ξ 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have := hξ.2 (ξ 0) (by rwa [← neg_varpi_le_xi])
    simp only [sub_self, norm_zero] at this
    linarith
  have hfin : ∀ ξ ∈ {ξ | MvPolynomial.eval ξ C.Δ ≠ 0}, (C.Ω.domRestrict C.p ⁻¹' {ξ}).Finite :=
    fun ξ _ => (Set.Finite.preimage Subtype.val_injective.injOn (hC.2.2.2 ξ)).subset
      fun y hy => ⟨y.2, hy⟩
  have hKc := (preimage_of_compact_is_compact_under_covering_map hC.2.2.1
    (continuousOn_iff_continuous_domRestrict.1 hp) hfin hdc_2 hDs).image continuous_subtype_val
  have tsupport_subset_x : Subtype.val '' (C.Ω.domRestrict C.p ⁻¹' D) ⊆ C.Ω := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  obtain ⟨M₀, h_continuous_bound⟩ := hKc.bddAbove_image (hφ.mono tsupport_subset_x)
  refine ⟨|M₀| + ∑ i, |c i|, fun y hy => ?_⟩
  have hsum : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  by_cases h_approx_growth : C.p y ∈ D
  · have := h_continuous_bound ⟨y, ⟨⟨y, hy⟩, h_approx_growth, rfl⟩, rfl⟩
    linarith [le_abs_self M₀]
  have h_witness_69 : ρ⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < ρ := by
    by_contra hcon
    push Not at hcon
    exact h_approx_growth ⟨hcon.1, fun b hb => hcon.2 b hb⟩
  have hinv : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ h_delta_bound_3 hρr.le
  have hr' : r⁻¹ < ‖C.p y 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p y 0 - b‖ < r := by
    rcases h_witness_69 with h | ⟨b, hb, h⟩
    · exact Or.inl (hinv.trans_lt h)
    · exact Or.inr ⟨b, hb, h.trans hρr⟩
  obtain ⟨⟨i, s⟩, ⟨hs, bounded_dependence_14⟩, -⟩ := hcov y hy hr'
  obtain ⟨-, sigma_component, -, injective_sigma⟩ := hσ i
  have hpy : C.p y 0 = branch_map (β i) (e i) s := bounded_dependence_14 ▸ (injective_sigma s hs).2
  have ht : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have h_j_bound_5 : ‖s‖ ^ e i < ρ := by
    cases hβ : β i with
    | none =>
      have hn : ‖C.p y 0‖ = (‖s‖ ^ e i)⁻¹ := by
        rw [hpy, hβ]
        simp [branch_map, norm_inv, norm_pow]
      rcases h_witness_69 with h | ⟨b, hb, h⟩
      · rw [hn] at h
        exact (inv_lt_inv₀ h_delta_bound_3 ht).1 h
      · exfalso
        have h1 := (hroots b hb).1
        have h2 := norm_sub_norm_le (C.p y 0) b
        have h3 : r⁻¹ < (‖s‖ ^ e i)⁻¹ := inv_strictAnti₀ ht hs.2
        rw [hn] at h2
        linarith
    | some b' =>
      have hb' := sigma_component b' hβ
      have hn : ‖C.p y 0 - b'‖ = ‖s‖ ^ e i := by
        rw [hpy, hβ]
        simp [branch_map, norm_pow]
      rcases h_witness_69 with h | ⟨b, hb, h⟩
      · exfalso
        have h1 := (hroots b' hb').1
        have h2 := norm_sub_norm_le (C.p y 0) b'
        rw [hn] at h2
        linarith [hs.2]
      · by_cases h_place_height_2 : b = b'
        · rw [h_place_height_2, hn] at h
          exact h
        · exfalso
          have h1 := (hroots b' hb').2 b hb h_place_height_2
          have h2 : ‖b - b'‖ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := by
            calc ‖b - b'‖ = ‖(C.p y 0 - b') - (C.p y 0 - b)‖ := by congr 1; ring
              _ ≤ ‖C.p y 0 - b'‖ + ‖C.p y 0 - b‖ := norm_sub_le _ _
          rw [hn] at h2
          linarith [hs.2]
  have hsδ : ‖s‖ < δ i := by
    by_contra independent_on_Z
    push Not at independent_on_Z
    have := pow_le_pow_left₀ (h_delta_4 i).le independent_on_Z (e i)
    linarith [h_delta_le_rho_delta i]
  have phi_comp_i_eq_s := hc i s hs.1 hsδ
  rw [bounded_dependence_14] at phi_comp_i_eq_s
  have := (abs_le.1 phi_comp_i_eq_s).2
  linarith [Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i),
    le_abs_self (c i), abs_nonneg M₀]

private lemma continuous_on_function_on_domain (threshold_bound_2 : covering_basic_properties) {n : ℕ} {X : Type} [TopologicalSpace X]
    {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) : ContinuousOn φ U.Ω := by
  have hcont := (threshold_bound_2 n X U hU).2.2.2.2.2.1
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hpos⟩ := hB
    have hsq : ContinuousOn (fun x => ∑ i, ‖W i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((hcont _ (hW i).1).norm).pow 2
    exact (hsq.log fun x hx => (hpos x hx).1.ne').congr fun x hx => (hpos x hx).2
  | zero => exact continuousOn_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ _ h => exact h.const_smul a

private lemma chart_witnesses_global_property {Y : Type} [TopologicalSpace Y] {C : structure_with_polynomial_data Y 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (h_log_bound_14 : C.chart_parametrization_condition β e σ r)
    (i : Fin k) : C.power_series_interpolation_condition (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := h_log_bound_14
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hlt : IsOpen {s : ℂ | ‖s‖ ^ e i < r} := isOpen_lt (continuous_norm.pow _) continuous_const
  have hopen : IsOpen (punctured_disk (e i) r) := isOpen_ne.inter hlt
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ punctured_disk (e i) r := by
    have h0 : {s : ℂ | ‖s‖ ^ e i < r} ∈ 𝓝 (0 : ℂ) :=
      hlt.mem_nhds (by simp [zero_pow he.ne', hr])
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s h1 h2 using ⟨h2, h1⟩
  refine ⟨homogeneous_form_eval_diophantine_approximation_main_2.mono fun s hs => ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩, fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  have heq : (fun s => branch_map (β i) (e i) s) =ᶠ[𝓝[≠] 0] fun s => C.p (σ i s) 0 :=
    homogeneous_form_eval_diophantine_approximation_main_2.mono fun s hs => (hmem s hs).2.symm
  refine MeromorphicAt.congr ?_ heq
  have house_pow_le_pow_house : AnalyticAt ℂ (fun s : ℂ => s ^ e i) 0 := by fun_prop
  cases β i with
  | none => exact house_pow_le_pow_house.meromorphicAt.inv
  | some b => exact (analyticAt_const.add house_pow_le_pow_house).meromorphicAt

theorem prop_implication_a_main : prop_implication_a_monodromy_covering_lifts := by
  intro f_is_additive admissible_axioms_2 n X _ U A θ hU hθ det_bound_divisibility gen_val_le_one Y _ C ι hC h_extra_82 hmaps infimum_related_value
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.mpr A.principal.covering
  have continuous_on_proj : ContinuousOn (A.π ∘ ι) C.Ω := hcov.continuous.comp_continuousOn h_extra_82
  refine gen_val_le_one Y C (A.π ∘ ι) hC continuous_on_proj hmaps infimum_related_value ?_
  obtain ⟨k, β, e, σ, r, h_log_bound_14⟩ := f_is_additive.two_element_finset Y C hC.1
  have h_intro_b := ((admissible_axioms_2 n X U hU).2 1 Y C (A.π ∘ ι) hC.1 continuous_on_proj hmaps infimum_related_value).1
  have hφc : ContinuousOn (θ ∘ (A.π ∘ ι)) C.Ω :=
    (continuous_on_function_on_domain f_is_additive.lintegral_tsum_ite_eq_change_of_vars hU hθ).comp continuous_on_proj hmaps
  have hb : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |(θ ∘ (A.π ∘ ι)) (σ i s)| ≤ c := by
    intro i
    have h_chart_witness := h_intro_b (σ i) (chart_witnesses_global_property h_log_bound_14 i)
    obtain ⟨a, c, hc⟩ := ((admissible_axioms_2 n X U hU).1 _ h_chart_witness).2.2 θ hθ
    have hmono := det_bound_divisibility _ a h_chart_witness ⟨c, hc⟩
    have ha : a = 0 := by
      obtain ⟨-, -, hσ, -⟩ := id h_log_bound_14
      obtain ⟨he, -, hcont, hmem⟩ := hσ i
      have h_j_bound_5 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ e i < r := by
        have h0 : {ρ : ℝ | ρ ^ e i < r} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_lt (continuous_pow _) continuous_const).mem_nhds (by simp [zero_pow he.ne', h_log_bound_14.1])
        exact nhdsWithin_le_nhds h0
      obtain ⟨ρ, hρ, hρr, h_delta_bound_3⟩ := (hmono.and (h_j_bound_5.and self_mem_nhdsWithin)).exists
      have h_deriv_bound_7 : ∀ t, circleMap 0 ρ t ∈ punctured_disk (e i) r := fun t =>
        ⟨circleMap_ne_center (ne_of_gt h_delta_bound_3), by rwa [norm_circleMap_zero, abs_of_pos h_delta_bound_3]⟩
      have hγ : ContinuousOn (fun t => ι (σ i (circleMap 0 ρ t))) (Icc 0 (2 * Real.pi)) :=
        h_extra_82.comp (hcont.comp (continuous_circleMap 0 ρ).continuousOn fun t _ => h_deriv_bound_7 t)
          fun t _ => (hmem _ (h_deriv_bound_7 t)).1
      have hper : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
        simpa using periodic_circleMap 0 ρ 0
      exact (hρ _ hγ (fun t _ => rfl) 1 (by simp only [one_smul, hper])).mp rfl
    refine ⟨c, hc.mono fun s hs => ?_⟩
    simpa [ha] using hs
  obtain ⟨M, hM⟩ := bounded_real_function_on_chart_domain hC.1 (f_is_additive.lintegral_tsum_ite_eq_change_of_vars 1 Y C hC.1).1 h_log_bound_14 hφc hb
  exact ⟨M, fun y hy => by simpa using hM y hy⟩

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
