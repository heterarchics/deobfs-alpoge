import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace chart_measure_transfer

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {Y : Type} [MeasurableSpace Y] {n : ℕ} [TopologicalSpace Y]

theorem measurable_embedding_dom_restrict (C : measurable_fibration_structure Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hg : C.manifold_structure) {O : Set (complex_vector_main_multivariable_approximation n)}
    {σ : complex_vector_main_multivariable_approximation n → Y} (hs : C.local_section O σ) : MeasurableEmbedding (O.domRestrict σ) := by
  have := hG.borel
  have hc : Continuous (O.domRestrict σ) := continuousOn_iff_continuous_domRestrict.1 hs.2.2.1
  have hind : IsInducing (O.domRestrict σ) := by
    refine IsInducing.of_comp hc hG.cont ?_
    have : C.p ∘ O.domRestrict σ = Subtype.val := by
      funext ξ; exact hs.2.2.2 ξ ξ.2
    rw [this]; exact IsInducing.subtypeVal
  have hinj : Function.Injective (O.domRestrict σ) := by
    intro a b hab
    apply Subtype.ext
    have := congrArg C.p hab
    simpa [hs.2.2.2 a a.2, hs.2.2.2 b b.2] using this
  have hrange : IsOpen (range (O.domRestrict σ)) := by
    rw [range_domRestrict]; exact (hg.lintegral_tsum_ite_eq_change_of_vars O σ hs).1
  exact (IsOpenEmbedding.mk ⟨hind, hinj⟩ hrange).measurableEmbedding

theorem tsum_indicator_chart_fiber (C : measurable_fibration_structure Y n) {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Y} (hs : C.local_section O σ)
    (A : Set Y) (ξ : complex_vector_main_multivariable_approximation n) :
    ∑' x : C.p ⁻¹' {ξ}, (A ∩ σ '' O).indicator (1 : Y → ℝ≥0∞) x =
      {η | η ∈ O ∧ σ η ∈ A}.indicator 1 ξ := by
  classical
  by_cases h : ξ ∈ O ∧ σ ξ ∈ A
  · rw [indicator_of_mem (show ξ ∈ {η | η ∈ O ∧ σ η ∈ A} from h)]
    have hp : σ ξ ∈ C.p ⁻¹' {ξ} := by simp [hs.2.2.2 ξ h.1]
    rw [tsum_eq_single (⟨σ ξ, hp⟩ : C.p ⁻¹' {ξ})]
    · exact indicator_of_mem (show σ ξ ∈ A ∩ σ '' O from ⟨h.2, mem_image_of_mem σ h.1⟩) _
    · rintro ⟨x, hx⟩ kernel_nonzero
      apply indicator_of_notMem
      rintro ⟨-, η, hη, rfl⟩
      apply kernel_nonzero
      have : η = ξ := by
        have := hs.2.2.2 η hη
        simp only [mem_preimage, mem_singleton_iff] at hx
        rw [← this, hx]
      subst this; rfl
  · rw [indicator_of_notMem (show ξ ∉ {η | η ∈ O ∧ σ η ∈ A} from h)]
    apply ENNReal.tsum_eq_zero.2
    rintro ⟨x, hx⟩
    apply indicator_of_notMem
    rintro ⟨hxA, η, hη, rfl⟩
    apply h
    have h1 : η = ξ := by
      have h2 : C.p (σ η) = ξ := hx
      rwa [hs.2.2.2 η hη] at h2
    subst h1
    exact ⟨hη, hxA⟩

theorem measure_restrict_eq_map_comap (C : measurable_fibration_structure Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hg : C.manifold_structure) {O : Set (complex_vector_main_multivariable_approximation n)}
    {σ : complex_vector_main_multivariable_approximation n → Y} (hs : C.local_section O σ) :
    C.μ.restrict (σ '' O) = Measure.map (O.domRestrict σ) (Measure.comap Subtype.val volume) := by
  have := hG.borel
  have he := measurable_embedding_dom_restrict C hG hg hs
  have hO : MeasurableSet O := hs.1.measurableSet
  have complex_sign_to_zmod2 : MeasurableEmbedding (Subtype.val : O → complex_vector_main_multivariable_approximation n) := MeasurableEmbedding.subtype_coe hO
  have h_zero_locus_prop : MeasurableSet (σ '' O) := (hg.lintegral_tsum_ite_eq_change_of_vars O σ hs).1.measurableSet
  ext A hA
  rw [Measure.restrict_apply hA, he.map_apply, complex_sign_to_zmod2.comap_apply]
  have hS : Subtype.val '' (O.domRestrict σ ⁻¹' A) = {η | η ∈ O ∧ σ η ∈ A} := by
    ext η; constructor
    · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ.2, hξ⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨η, h1⟩, h2, rfl⟩
  have local_smoothness : MeasurableSet {η | η ∈ O ∧ σ η ∈ A} := by
    rw [← hS]; exact complex_sign_to_zmod2.measurableSet_image.2 (he.measurable hA)
  rw [hS, ← lintegral_indicator_one (hA.inter h_zero_locus_prop), hG.mass _ (measurable_one.indicator
    (hA.inter h_zero_locus_prop))]
  simp_rw [tsum_indicator_chart_fiber C hs A]
  rw [lintegral_indicator_one local_smoothness, Measure.restrict_apply local_smoothness]
  congr 1
  exact inter_eq_left.2 (fun η hη => hs.2.1 hη.1)

theorem ae_iff_and_integral_change_of_vars (C : measurable_fibration_structure Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hg : C.manifold_structure) : ∀ O σ, C.local_section O σ →
    (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔ ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧
      ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ) := by
  intro O σ hs
  have hO : MeasurableSet O := hs.1.measurableSet
  refine ⟨fun P => ?_, fun g => ?_⟩
  · rw [measure_restrict_eq_map_comap C hG hg hs, (measurable_embedding_dom_restrict C hG hg hs).ae_map_iff, ae_restrict_iff_subtype hO]
    rfl
  · rw [measure_restrict_eq_map_comap C hG hg hs, (measurable_embedding_dom_restrict C hG hg hs).lintegral_map, ← lintegral_subtype_comap hO]
    rfl

theorem chart_measure_structure_transfer (C : measurable_fibration_structure Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hg : C.manifold_structure) : C.measure_structure_fiber_bundle_lifts_and_structures := by
  have := hG.borel
  have := hG.second
  have := hG.t2
  have hdom : MeasurableSet C.base_preimage := (hG.isOpen.preimage hG.cont).measurableSet
  have pm_intertwining_2 : Measurable C.p := hG.cont.measurable
  have hae : ∀ᵐ x ∂C.μ, x ∈ C.base_preimage := by
    rw [ae_iff]
    have hm : MeasurableSet {x | ¬ x ∈ C.base_preimage} := hdom.compl
    rw [← lintegral_indicator_one hm, hG.mass _ (measurable_one.indicator hm),
      setLIntegral_congr_fun hG.isOpen.measurableSet (g := fun _ => 0) ?_, lintegral_zero]
    intro ξ hξ
    apply ENNReal.tsum_eq_zero.2
    rintro ⟨x, hx⟩
    apply indicator_of_notMem
    simp only [mem_setOf_eq, not_not]
    show C.p x ∈ C.base
    rw [show C.p x = ξ from hx]; exact hξ
  have hsplit : ∀ O d (σ : Fin d → complex_vector_main_multivariable_approximation n → Y), IsOpen O → C.is_local_section_tuple O σ →
      C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O) := by
    intro O d σ hO homogeneous_submodule_as_span
    have hU : C.p ⁻¹' O = ⋃ i, σ i '' O := by
      ext x; constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := (homogeneous_submodule_as_span.2 (C.p x) hx).2.2 (show x ∈ C.p ⁻¹' {C.p x} from rfl)
        exact mem_iUnion.2 ⟨i, C.p x, hx, hi⟩
      · intro hx
        obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hx
        show C.p (σ i η) ∈ O
        rw [(homogeneous_submodule_as_span.1 i).2.2.2 η hη]; exact hη
    rw [hU, Measure.restrict_iUnion, Measure.sum_fintype]
    · intro i j hij
      show Disjoint (σ i '' O) (σ j '' O)
      refine disjoint_left.2 ?_
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have hab : b = a := by
        have h2 := congrArg C.p hba
        rwa [(homogeneous_submodule_as_span.1 j).2.2.2 b hb, (homogeneous_submodule_as_span.1 i).2.2.2 a ha] at h2
      subst hab
      exact hij ((homogeneous_submodule_as_span.2 _ ha).2.1 (mem_univ i) (mem_univ j) hba.symm)
    · intro i; exact (hg.lintegral_tsum_ite_eq_change_of_vars O (σ i) (homogeneous_submodule_as_span.1 i)).1.measurableSet
  have hfin : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤ := by
    intro K hK log_approx_bound
    rw [← Measure.map_apply pm_intertwining_2 hK.isClosed.measurableSet]
    refine hK.measure_lt_top_of_nhdsWithin fun ξ hξ => ?_
    obtain ⟨r, hr, computable_bound_existence_established⟩ := Metric.isOpen_iff.1 hG.isOpen ξ (log_approx_bound hξ)
    refine ⟨ball ξ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ hr), ?_⟩
    rw [Measure.map_apply pm_intertwining_2 measurableSet_ball]
    obtain ⟨d, σ, homogeneous_submodule_as_span⟩ := hG.split (ball ξ r) isOpen_ball (convex_ball ξ r) computable_bound_existence_established
    rw [← Measure.restrict_apply_univ, hsplit _ d σ isOpen_ball homogeneous_submodule_as_span, Measure.coe_finset_sum,
      Finset.sum_apply]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    have h1 := (ae_iff_and_integral_change_of_vars C hG hg _ _ (homogeneous_submodule_as_span.1 i)).2 (fun _ => 1)
    simp only [setLIntegral_one] at h1
    rw [Measure.restrict_apply_univ, h1]
    exact measure_ball_lt_top
  have last_component_3 : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.base_preimage →
      ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
    intro g alg_elem_in_bot_over_alg_closed
    classical
    have hm : Measurable (C.base_preimage.indicator g) := by
      rw [← piecewise_eq_indicator]
      exact alg_elem_in_bot_over_alg_closed.measurable_piecewise continuousOn_const hdom
    rw [lintegral_congr_ae (hae.mono fun x hx => (indicator_of_mem hx g).symm), hG.mass _ hm]
    refine setLIntegral_congr_fun hG.isOpen.measurableSet fun ξ hξ => ?_
    refine tsum_congr fun x => indicator_of_mem ?_ g
    show C.p x ∈ C.base
    rw [show C.p x = ξ from x.2]; exact hξ
  refine ⟨hae, hfin, last_component_3, hsplit, ae_iff_and_integral_change_of_vars C hG hg, ?_, ?_⟩
  · intro E _ _ O σ g hs
    have hO : MeasurableSet O := hs.1.measurableSet
    have he := measurable_embedding_dom_restrict C hG hg hs
    refine ⟨?_, fun q => ?_⟩
    · rw [measure_restrict_eq_map_comap C hG hg hs, he.integral_map, ← integral_subtype_comap hO]; rfl
    · rw [measure_restrict_eq_map_comap C hG hg hs, he.memLp_map_measure_iff, ← map_comap_subtype_coe hO,
        (MeasurableEmbedding.subtype_coe hO).memLp_map_measure_iff]; rfl
  · intro E _ g alg_elem_in_bot_over_alg_closed
    have aeval_homogeneous_scaling_span_integrality_transcendence : AEStronglyMeasurable g C.μ := by
      have h1 := alg_elem_in_bot_over_alg_closed.aestronglyMeasurable (μ := C.μ) hdom
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at h1
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ K, IsCompact K → K ⊆ C.base → ∃ M, ∀ x ∈ C.p ⁻¹' K, ‖g x‖ ≤ M := by
      intro K hK log_approx_bound
      exact (hg.proper K hK log_approx_bound).exists_bound_of_continuousOn (alg_elem_in_bot_over_alg_closed.mono (preimage_mono log_approx_bound))
    refine ⟨aeval_homogeneous_scaling_span_integrality_transcendence, fun K q hK => ?_, fun W hW s_comp_c_eq h_bound_74 => ?_⟩
    · obtain ⟨hKc, log_approx_bound, h0⟩ := hK
      have hs : MeasurableSet (C.p ⁻¹' K) := pm_intertwining_2 hKc.isClosed.measurableSet
      obtain ⟨M, hM⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure K hKc log_approx_bound
      have : IsFiniteMeasure (C.μ.restrict (C.p ⁻¹' K)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin K hKc log_approx_bound⟩
      have hr : MemLp g q (C.μ.restrict (C.p ⁻¹' K)) :=
        MemLp.of_bound aeval_homogeneous_scaling_span_integrality_transcendence.restrict M (ae_restrict_of_forall_mem hs hM)
      have heq : g =ᵐ[C.μ] (C.p ⁻¹' K).indicator g := by
        refine hae.mono fun x hx => ?_
        by_cases hxK : x ∈ C.p ⁻¹' K
        · rw [indicator_of_mem hxK]
        · rw [indicator_of_notMem hxK, h0 x hx hxK]
      exact (memLp_congr_ae heq).2 ((memLp_indicator_iff_restrict hs).2 hr)
    · obtain ⟨M, hM⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (closure W) s_comp_c_eq h_bound_74
      have hsub : C.p ⁻¹' W ⊆ C.p ⁻¹' closure W := preimage_mono subset_closure
      have hs : MeasurableSet (C.p ⁻¹' W) := (hW.preimage hG.cont).measurableSet
      refine ⟨⟨M, fun x hx => hM x (hsub hx)⟩, fun q => ?_⟩
      have : IsFiniteMeasure (C.μ.restrict (C.p ⁻¹' W)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono hsub).trans_lt (hfin _ s_comp_c_eq h_bound_74)⟩
      show MemLp g q (C.μ.restrict (C.p ⁻¹' W))
      exact MemLp.of_bound aeval_homogeneous_scaling_span_integrality_transcendence.restrict M
        (ae_restrict_of_forall_mem hs fun x hx => hM x (hsub hx))

end chart_measure_transfer

theorem chart_measure_transfer : manifold_implies_measure_axiom_main_implication_framework_2 := by
  intro bound_result n Y _ _ C hG
  exact chart_measure_transfer.chart_measure_structure_transfer C hG (bound_result n Y C hG)

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
