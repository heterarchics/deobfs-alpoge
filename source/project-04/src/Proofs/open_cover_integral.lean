import Proofs.local_section_smoothness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.chart_change_of_variables_cover
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : structure_with_polynomial_data X n} {J : X → ℂ}

theorem finite_ball_covering (sh : covering_basic_properties) (upper_half_digit : covering_measure_properties) (hU : U.valid_branch_chart) (h : U.graded_automorphism V J) :
    ∃ N : ℕ → Set X, (∀ k, IsOpen (N k)) ∧ V.Ω ⊆ ⋃ k, N k ∧ ∀ k, ∃ O σ, U.local_section O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N k ∩ U.Ω ⊆ σ '' O := by
  have hs := refinement_domain_subset h
  have key : ∀ x ∈ V.Ω, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ O σ, U.local_section O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N ∩ U.Ω ⊆ σ '' O := by
    intro x hx
    obtain ⟨O', τ, -, -, hτ⟩ := is_local_section_of_valid sh h.1 x hx
    have hV := refinement_open_in_parent sh hU h hx
    have hA : {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝[U.Ω] x := by
      refine inter_mem hV ?_
      rw [nhdsWithin_restrict'' _ hV, inter_eq_right.2 hs]
      exact hτ
    obtain ⟨r, hr, σ, hσ, e⟩ := local_section_through_point sh hU (hs hx)
    have hm : σ ⁻¹' {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝 (U.p x) := by
      rw [← mem_map, section_maps_nhdp_to_nhdp sh hU hσ (mem_ball_self hr), e]
      exact hA
    obtain ⟨O, hO, hOo, h_x_ne_zero⟩ := _root_.mem_nhds_iff.1 (inter_mem hm (ball_mem_nhds _ hr))
    have h_sigma_2 := analytic_on_subset_covering_map_analytic_foundations hσ hOo fun ξ hξ => (hO hξ).2
    have hasFDeriv_im_of_hasDerivAt : σ '' O ∈ 𝓝[U.Ω] x := by
      rw [← e, ← section_maps_nhdp_to_nhdp sh hU h_sigma_2 h_x_ne_zero]
      exact image_mem_map (hOo.mem_nhds h_x_ne_zero)
    obtain ⟨N, hN, h_alpha_coord_eq, hsub⟩ := mem_nhdsWithin.1 hasFDeriv_im_of_hasDerivAt
    refine ⟨N, hN, h_alpha_coord_eq, O, σ, h_sigma_2, fun ξ hξ => (hO hξ).1.1, fun ξ hξ ζ hζ hp => ?_, hsub⟩
    have : σ ξ = σ ζ := by rw [← (hO hξ).1.2, ← (hO hζ).1.2]; exact congrArg τ hp
    rw [← (h_sigma_2.2.2 ξ hξ).2, ← (h_sigma_2.2.2 ζ hζ).2, this]
  choose N hN h_alpha_coord_eq hO using key
  have := (upper_half_digit n X V h.1).1.2.1
  obtain ⟨s, eval2_homogeneous_scaling_compatible_embedding_lifting, hcov⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : V.Ω => Subtype.val ⁻¹' N x x.2)
    fun x => ((hN x x.2).preimage continuous_subtype_val).mem_nhds (h_alpha_coord_eq x x.2)
  have hmem : ∀ x : V.Ω, ∃ y ∈ s, x.1 ∈ N y y.2 := fun x => by simpa using hcov.ge (mem_univ x)
  obtain ⟨x₀, hx₀⟩ := h.2.1
  obtain ⟨c, hc⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting.exists_eq_range ((hmem ⟨x₀, hx₀⟩).imp fun y hy => hy.1)
  refine ⟨fun k => N (c k) (c k).2, fun k => hN _ _, fun x hx => ?_, fun k => hO _ _⟩
  obtain ⟨y, hy, hxy⟩ := hmem ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := hc.subset hy
  exact mem_iUnion.2 ⟨k, hxy⟩

theorem countable_sum_integral_exchange (upper_half_digit : covering_measure_properties) [MeasurableSpace X] [BorelSpace X] (hU : U.valid_branch_chart) {g : ℕ → X → ℝ≥0∞}
    (hg : ∀ k, Measurable (U.Ω.domRestrict (g k))) : U.top_val (fun x => ∑' k, g k x) = ∑' k, U.top_val (g k) := by
  obtain ⟨μ, -, -, hμ⟩ := (upper_half_digit n X U hU).1.2.2.2
  rw [(hμ (fun x => ∑' k, g k x) (Measurable.tsum hg)).2]
  simp only [fun k => (hμ _ (hg k)).2]
  exact lintegral_tsum fun k => (hg k).aemeasurable

theorem measurable_indicator_continuous [MeasurableSpace X] [BorelSpace X] {A S : Set X} {F : X → ℝ≥0∞}
    (hS : MeasurableSet S) (hF : ContinuousOn F (S ∩ A)) : Measurable (A.domRestrict (S.indicator F)) := by
  classical
  have hc : ContinuousOn (fun x : A => F x) (Subtype.val ⁻¹' S) :=
    hF.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩
  have := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const (measurable_subtype_coe hS)
  convert this using 1
  ext x
  simp [indicator, piecewise]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.chart_change_of_variables_cover
