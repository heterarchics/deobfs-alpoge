import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace chart_section_properties

open main_multivariable_approximation (complex_vector_main_multivariable_approximation)
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} {C : measurable_fibration_structure Y n}

lemma chart_section_iff {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Y} : C.local_section O σ ↔
    IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ := Iff.rfl

lemma chart_section_continuous_at {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Y} (h : C.local_section O σ) {ξ : complex_vector_main_multivariable_approximation n}
    (hξ : ξ ∈ O) : ContinuousAt σ ξ := by
  obtain ⟨h1, -, h3, -⟩ := chart_section_iff.1 h
  exact h3.continuousAt (h1.mem_nhds hξ)

lemma chart_section_eventually {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Y} (h : C.local_section O σ) {ξ : complex_vector_main_multivariable_approximation n}
    (hξ : ξ ∈ O) : ∀ᶠ η in 𝓝 ξ, η ∈ O ∧ C.p (σ η) = η := by
  obtain ⟨h1, -, -, h4⟩ := chart_section_iff.1 h
  exact (show ∀ᶠ η in 𝓝 ξ, η ∈ O from h1.mem_nhds hξ).mono fun η hη => ⟨hη, h4 η hη⟩

lemma chart_section_image_in_range {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Y} (h : C.local_section O σ) {ξ : complex_vector_main_multivariable_approximation n}
    (hξ : ξ ∈ O) : σ ξ ∈ C.base_preimage := by
  obtain ⟨-, h2, -, h4⟩ := chart_section_iff.1 h
  show C.p (σ ξ) ∈ C.base
  rw [h4 ξ hξ]
  exact h2 hξ

lemma sec_agrees_with_section_locally (hC : C.good_function_structure_probabilistic_independence_bounds) {y : Y} (hy : y ∈ C.base_preimage) {τ : complex_vector_main_multivariable_approximation n → Y} {ξ : complex_vector_main_multivariable_approximation n}
    (hc : ContinuousAt τ ξ) (h0 : τ ξ = y) (hp : ∀ᶠ η in 𝓝 ξ, C.p (τ η) = η) :
    C.sec y =ᶠ[𝓝 ξ] τ := by
  subst h0
  have h1 : ∀ᶠ η in 𝓝 ξ, C.sec (τ ξ) (C.p (τ η)) = τ η := hc.eventually (hC.sec _ hy).2
  filter_upwards [h1, hp] with η h1 hp
  rw [hp] at h1
  exact h1

lemma sec_composes_with_chart_section (hC : C.good_function_structure_probabilistic_independence_bounds) {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Y} (h : C.local_section O σ)
    {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) : C.sec (σ ξ) =ᶠ[𝓝 ξ] σ :=
  sec_agrees_with_section_locally hC (chart_section_image_in_range h hξ) (chart_section_continuous_at h hξ) rfl ((chart_section_eventually h hξ).mono fun _ h => h.2)

omit [MeasurableSpace Y] in
lemma distinct_continuous_maps_separated [T2Space Y] {τ τ' : complex_vector_main_multivariable_approximation n → Y} {ξ : complex_vector_main_multivariable_approximation n} (hc : ContinuousAt τ ξ)
    (hc' : ContinuousAt τ' ξ) (kernel_nonzero : τ ξ ≠ τ' ξ) : ∀ᶠ η in 𝓝 ξ, τ η ≠ τ' η := by
  obtain ⟨u, v, hu, fatou_component, huv⟩ := t2_separation_nhds kernel_nonzero
  filter_upwards [hc.eventually hu, hc'.eventually fatou_component] with η h1 h2
  exact huv.ne_of_mem h1 h2

lemma sec_is_local_section (hC : C.good_function_structure_probabilistic_independence_bounds) {x : Y} (hx : x ∈ C.base_preimage) :
    (∃ O, C.local_section O (C.sec x) ∧ C.p x ∈ O) ∧ C.sec x (C.p x) = x :=
  ⟨(hC.sec x hx).1, (hC.sec x hx).2.self_of_nhds⟩


lemma stalk_ring_hom_condition_implies_extension (full_closure_structure_instance : full_closure_properties_bundle) (hC : C.good_function_structure_probabilistic_independence_bounds) : C.manifold_structure := by
  have := hC.t2
  have := hC.borel
  refine ⟨?restrict, fun x hx => (sec_is_local_section hC hx).2, ?of_target, fun O σ hO => ?lintegral_tsum_ite_eq_change_of_vars, ?unique,
    ?proper, ?smooth, ?pull, ?V_smoothness_transfer, ?lift⟩
  case restrict =>
    intro B hB h_extra_bound_3
    refine ⟨hC.t2, hC.second, hC.borel, hB, hC.cont, ?_, ?_, ?_⟩
    · intro x hx
      have hxd : x ∈ C.base_preimage := h_extra_bound_3 hx
      obtain ⟨O, hO, h_x_ne_zero⟩ := (hC.sec x hxd).1
      obtain ⟨h1, -, h3, h4⟩ := chart_section_iff.1 hO
      exact ⟨⟨O ∩ B, chart_section_iff.2 ⟨h1.inter hB, inter_subset_right, h3.mono inter_subset_left,
        fun ξ hξ => h4 ξ hξ.1⟩, h_x_ne_zero, hx⟩, (hC.sec x hxd).2⟩
    · intro O hO hc psi_maps_into_b
      obtain ⟨d, σ, hs, hb⟩ := hC.split O hO hc (psi_maps_into_b.trans h_extra_bound_3)
      refine ⟨d, σ, fun i => ?_, hb⟩
      obtain ⟨h1, -, h3, h4⟩ := chart_section_iff.1 (hs i)
      exact chart_section_iff.2 ⟨h1, psi_maps_into_b, h3, h4⟩
    · intro g hg
      have hm : MeasurableSet (C.p ⁻¹' B) := (hB.preimage hC.cont).measurableSet
      show ∫⁻ x, g x ∂(C.μ.restrict (C.p ⁻¹' B)) = ∫⁻ ξ in B, ∑' x : C.p ⁻¹' {ξ}, g x
      rw [← lintegral_indicator hm, hC.mass _ (hg.indicator hm)]
      have last_component_3 : ∀ ξ, ∑' x : C.p ⁻¹' {ξ}, (C.p ⁻¹' B).indicator g x =
          B.indicator (fun ξ => ∑' x : C.p ⁻¹' {ξ}, g x) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ B
        · rw [indicator_of_mem hξ]
          refine tsum_congr fun x => indicator_of_mem ?_ g
          show C.p x.1 ∈ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
        · rw [indicator_of_notMem hξ]
          refine (tsum_congr fun x => indicator_of_notMem ?_ g).trans tsum_zero
          show C.p x.1 ∉ B
          rw [show C.p x.1 = ξ from x.2]
          exact hξ
      simp_rw [last_component_3]
      rw [lintegral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
        inter_eq_left.2 h_extra_bound_3]
  case of_target =>
    intro x hx
    obtain ⟨O, hO, h_x_ne_zero⟩ := (sec_is_local_section hC hx).1
    filter_upwards [chart_section_eventually hO h_x_ne_zero] with ξ hξ
    exact ⟨chart_section_image_in_range hO hξ.1, hξ.2, sec_composes_with_chart_section hC hO hξ.1⟩
  case lintegral_tsum_ite_eq_change_of_vars =>
    refine ⟨?_, fun ξ hξ => sec_composes_with_chart_section hC hO hξ⟩
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨hOo, -, -, h4⟩ := chart_section_iff.1 hO
    have hpc : Tendsto C.p (𝓝 (σ ξ)) (𝓝 ξ) := by
      have := hC.cont.tendsto (σ ξ)
      rwa [h4 ξ hξ] at this
    have h2 := hpc.eventually ((sec_composes_with_chart_section hC hO hξ).and (hOo.mem_nhds hξ : ∀ᶠ η in 𝓝 ξ, η ∈ O))
    filter_upwards [(hC.sec _ (chart_section_image_in_range hO hξ)).2, h2] with w h1 h2
    exact ⟨C.p w, h2.2, h2.1.symm.trans h1⟩
  case unique =>
    rintro O σ σ' hO h_comap_bound hpre ⟨poly_family, h_aeval_eq_4, he⟩ ξ₁ h_sober_point_2
    by_contra h_left_ne_zero
    have hopen : ∀ ξ ∈ O, σ ξ = σ' ξ → ∀ᶠ η in 𝓝 ξ, σ η = σ' η := by
      intro ξ hξ h
      have a := sec_composes_with_chart_section hC hO hξ
      have b := sec_agrees_with_section_locally hC (chart_section_image_in_range hO hξ) (chart_section_continuous_at h_comap_bound hξ) h.symm
        ((chart_section_eventually h_comap_bound hξ).mono fun _ h => h.2)
      exact a.symm.trans b
    obtain ⟨ζ, h_nhds, h_bound_24, h_v_zeta_eq_one⟩ := hpre (interior {ξ | σ ξ = σ' ξ}) (interior {ξ | σ ξ ≠ σ' ξ})
      isOpen_interior isOpen_interior
      (fun ξ hξ => by
        by_cases h : σ ξ = σ' ξ
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen ξ hξ h))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 (distinct_continuous_maps_separated (chart_section_continuous_at hO hξ)
            (chart_section_continuous_at h_comap_bound hξ) h)))
      ⟨poly_family, h_aeval_eq_4, mem_interior_iff_mem_nhds.2 (hopen poly_family h_aeval_eq_4 he)⟩
      ⟨ξ₁, h_sober_point_2, mem_interior_iff_mem_nhds.2 (distinct_continuous_maps_separated (chart_section_continuous_at hO h_sober_point_2) (chart_section_continuous_at h_comap_bound h_sober_point_2) h_left_ne_zero)⟩
    have hu : ζ ∈ {ξ | σ ξ = σ' ξ} := interior_subset h_bound_24
    have fatou_component : ζ ∈ {ξ | σ ξ ≠ σ' ξ} := interior_subset h_v_zeta_eq_one
    exact fatou_component hu
  case proper =>
    intro K hK log_approx_bound
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (C.p ⁻¹' K) := hK.isClosed.preimage hC.cont
    have hε : ∀ ξ ∈ K, ∃ ε > 0, ball ξ ε ⊆ C.base := fun ξ hξ =>
      Metric.isOpen_iff.1 hC.isOpen ξ (log_approx_bound hξ)
    choose! ε hε0 h_free_module_equiv using hε
    have homogeneous_submodule_as_span : ∀ ξ, ∃ (d : ℕ) (σ : Fin d → complex_vector_main_multivariable_approximation n → Y), ξ ∈ K → C.is_local_section_tuple (ball ξ (ε ξ)) σ := by
      intro ξ
      by_cases hξ : ξ ∈ K
      · obtain ⟨d, σ, h⟩ := hC.split _ isOpen_ball (convex_ball _ _) (h_free_module_equiv ξ hξ)
        exact ⟨d, σ, fun _ => h⟩
      · exact ⟨0, Fin.elim0, fun h => absurd h hξ⟩
    choose d σ hσ using homogeneous_submodule_as_span
    obtain ⟨t, weighted_sum_bound_sieve_approximation_implications, hcov⟩ := hK.elim_nhds_subcover (fun ξ => ball ξ (ε ξ / 2))
      (fun ξ hξ => ball_mem_nhds ξ (half_pos (hε0 ξ hξ)))
    let S : complex_vector_main_multivariable_approximation n → Set Y := fun ξ =>
      ⋃ i : Fin (d ξ), Set.image (σ ξ i) (K ∩ closedBall ξ (ε ξ / 2))
    refine IsCompact.of_isClosed_subset (s := ⋃ ξ ∈ t, S ξ)
      (t.isCompact_biUnion fun ξ hξ => isCompact_iUnion fun i => ?_) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ?_
    · have h2_applied_2 := weighted_sum_bound_sieve_approximation_implications ξ hξ
      refine (hK.inter_right isClosed_closedBall).image_of_continuousOn ?_
      obtain ⟨-, -, h3, -⟩ := chart_section_iff.1 ((hσ ξ h2_applied_2).1 i)
      exact h3.mono fun η hη => mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hη.2)
        (half_lt_self (hε0 ξ h2_applied_2)))
    · intro z hz
      obtain ⟨ξ, h_nhds_witness_2, h_z_comp_eq_x⟩ := mem_iUnion₂.1 (hcov hz)
      have h2_applied_2 := weighted_sum_bound_sieve_approximation_implications ξ h_nhds_witness_2
      have h_xj_in_o : C.p z ∈ ball ξ (ε ξ) :=
        mem_ball.2 (lt_trans (mem_ball.1 h_z_comp_eq_x) (half_lt_self (hε0 ξ h2_applied_2)))
      obtain ⟨i, -, hi⟩ := ((hσ ξ h2_applied_2).2 (C.p z) h_xj_in_o).surjOn
        (show z ∈ C.p ⁻¹' {C.p z} from rfl)
      exact mem_iUnion₂.2 ⟨ξ, h_nhds_witness_2, mem_iUnion.2 ⟨i, ⟨C.p z, ⟨hz, mem_closedBall.2
        (le_of_lt (mem_ball.1 h_z_comp_eq_x))⟩, hi⟩⟩⟩
  case smooth =>
    intro E _ _ f hf
    refine ⟨fun x hx => ?_, fun O σ hO ξ hξ => ?_⟩
    · have h1 : ContinuousAt ((f ∘ C.sec x) ∘ C.p) x :=
        (hf x hx).continuousAt.comp hC.cont.continuousAt
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [(hC.sec x hx).2] with y hy
      simp only [Function.comp_apply, hy]
    · have h1 := hf _ (chart_section_image_in_range hO hξ)
      rw [(chart_section_iff.1 hO).2.2.2 ξ hξ] at h1
      exact (h1.congr_of_eventuallyEq ((sec_composes_with_chart_section hC hO hξ).fun_comp f).symm).contDiffWithinAt
  case pull =>
    intro E f x hx
    obtain ⟨O, hO, h_x_ne_zero⟩ := (sec_is_local_section hC hx).1
    filter_upwards [chart_section_eventually hO h_x_ne_zero] with ξ h
    show f (C.p (C.sec x ξ)) = f ξ
    rw [h.2]
  case V_smoothness_transfer =>
    intro f hf
    have hat : ∀ O σ, C.local_section O σ → ∀ ξ ∈ O, DifferentiableAt ℂ (f ∘ σ) ξ := by
      intro O σ hO ξ hξ
      have h1 := hf _ (chart_section_image_in_range hO hξ)
      rw [(chart_section_iff.1 hO).2.2.2 ξ hξ] at h1
      exact h1.congr_of_eventuallyEq ((sec_composes_with_chart_section hC hO hξ).fun_comp f).symm
    have han : ∀ x ∈ C.base_preimage, AnalyticAt ℂ (f ∘ C.sec x) (C.p x) := by
      intro x hx
      obtain ⟨O, hO, h_x_ne_zero⟩ := (sec_is_local_section hC hx).1
      exact ((full_closure_structure_instance.V_smoothness_transfer n O (chart_section_iff.1 hO).1).1 (f ∘ C.sec x)
        (fun ξ hξ => (hat O _ hO ξ hξ).differentiableWithinAt)).1 (C.p x) h_x_ne_zero
    exact ⟨fun x hx => (han x hx).contDiffAt.restrict_scalars ℝ, han,
      fun O σ hO ξ hξ => (hat O σ hO ξ hξ).differentiableWithinAt⟩
  case lift =>
    intro E _ _ O σ θ hO hθ hcs height_one_spectrum_of_maximal
    obtain ⟨hOo, h_witness_87, -, h4⟩ := chart_section_iff.1 hO
    have opaque_X_property_from_group_data : ∀ x ∈ σ '' O, C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      rw [h4 ξ hξ]
      filter_upwards [sec_composes_with_chart_section hC hO hξ, hOo.mem_nhds hξ] with η h1 h2
      show (σ '' O).indicator (θ ∘ C.p) (C.sec (σ ξ) η) = θ η
      rw [h1, indicator_of_mem (mem_image_of_mem σ h2)]
      show θ (C.p (σ η)) = θ η
      rw [h4 η h2]
    have hout : ∀ x ∈ C.base_preimage, x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0 := by
      intro x hx h_x_ne_zero
      obtain ⟨⟨O', h_comap_bound, h_not_in_o⟩, homogeneous_component_id⟩ := sec_is_local_section hC hx
      by_cases ht : C.p x ∈ tsupport θ
      · have hξ : C.p x ∈ O := height_one_spectrum_of_maximal ht
        have kernel_nonzero : C.sec x (C.p x) ≠ σ (C.p x) := by
          rw [homogeneous_component_id]
          exact fun h => h_x_ne_zero ⟨_, hξ, h.symm⟩
        filter_upwards [distinct_continuous_maps_separated (chart_section_continuous_at h_comap_bound h_not_in_o) (chart_section_continuous_at hO hξ) kernel_nonzero, chart_section_eventually h_comap_bound h_not_in_o]
          with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        refine indicator_of_notMem ?_ _
        rintro ⟨η', eta_bound, he⟩
        have : η' = η := by rw [← h4 η' eta_bound, he, h2.2]
        subst this
        exact h1 he.symm
      · have aeval_height_bound_height_valuation_bounds : ∀ᶠ η in 𝓝 (C.p x), η ∉ tsupport θ :=
          (isClosed_tsupport θ).isOpen_compl.mem_nhds ht
        filter_upwards [aeval_height_bound_height_valuation_bounds, chart_section_eventually h_comap_bound h_not_in_o] with η h1 h2
        show (σ '' O).indicator (θ ∘ C.p) (C.sec x η) = 0
        by_cases hm : C.sec x η ∈ σ '' O
        · rw [indicator_of_mem hm]
          show θ (C.p (C.sec x η)) = 0
          rw [h2.2]
          exact image_eq_zero_of_notMem_tsupport h1
        · exact indicator_of_notMem hm _
    refine ⟨fun x hx => ?_, ⟨hcs.isCompact, height_one_spectrum_of_maximal.trans h_witness_87, fun x hx ht => ?_⟩,
      fun x hx => ⟨opaque_X_property_from_group_data x, hout x hx⟩⟩
    · by_cases hm : x ∈ σ '' O
      · exact hθ.contDiffAt.congr_of_eventuallyEq (opaque_X_property_from_group_data x hm)
      · exact (contDiff_const (c := (0 : E))).contDiffAt.congr_of_eventuallyEq (hout x hx hm)
    · show (σ '' O).indicator (θ ∘ C.p) x = 0
      by_cases hm : x ∈ σ '' O
      · rw [indicator_of_mem hm]
        exact image_eq_zero_of_notMem_tsupport (f := θ) ht
      · exact indicator_of_notMem hm _

end chart_section_properties

theorem chart_section_properties : base_implies_germ := by
  intro full_closure_structure_instance n Y _ _ C hC
  exact _root_.bounded_height_framework.height_bound_conjectures_2.main_implication_framework.chart_section_properties.stalk_ring_hom_condition_implies_extension full_closure_structure_instance hC

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
