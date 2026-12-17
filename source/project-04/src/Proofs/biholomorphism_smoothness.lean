import Proofs.local_section_smoothness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : structure_with_polynomial_data X n} {f : X → ℂ}

structure local_biholomorphism_structure (U V : structure_with_polynomial_data X n) : Prop where
  subset : V.Ω ⊆ U.Ω
  mem_nhdsWithin : ∀ x ∈ V.Ω, V.Ω ∈ 𝓝[U.Ω] x
  structure_diff_at_zero_2 : ∀ i, (step_indicator_diff_orthogonal_pair_lattice_steps U V).holomorphic_on_chart fun x => V.p x i
  det_ne_zero : ∀ O σ, U.local_section O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det ≠ 0

theorem local_biholomorphism_structure.elim_2 (sh : covering_basic_properties) (hU : U.valid_branch_chart) (h : local_biholomorphism_structure U V) {x : X} (hx : x ∈ V.Ω) :
    ∃ (O : Set (complex_vector_main_multivariable_approximation n)) (T : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n), IsOpen O ∧ U.p x ∈ O ∧ DifferentiableOn ℂ T O ∧
      (fderiv ℂ T (U.p x)).det ≠ 0 ∧ ∀ᶠ y in 𝓝[V.Ω] x, T (U.p y) = V.p y := by
  obtain ⟨O, σ, hσ, hO, he⟩ := is_local_section_restrict sh hU h.subset h.mem_nhdsWithin x hx
  have phi_u : U.local_section O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.subset (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩
  refine ⟨O, V.p ∘ σ, hσ.1, hO, differentiableOn_pi.2 fun i => h.structure_diff_at_zero_2 i O σ hσ,
    h.det_ne_zero O σ phi_u _ hO (hσ.2.2 _ hO).1, he.mono fun y hy => ?_⟩
  exact congrArg V.p hy

theorem local_biholomorphism_structure.local_homeomorph_from_chart_map (hU : U.valid_branch_chart) (h : local_biholomorphism_structure U V) :
    IsLocalHomeomorph (V.Ω.domRestrict U.p) := by
  have hi : IsOpenEmbedding (inclusion h.subset) := .inclusion h.subset (isOpen_iff_mem_nhds.2 fun x hx =>
    preimage_coe_mem_nhds_subtype.2 (h.mem_nhdsWithin x hx))
  have hp : IsLocalHomeomorph (U.Ω.domRestrict U.p) := fun x => hU.2.2.1.isLocalHomeomorphOn x (hU.2.1 x x.2)
  exact hp.comp hi.isLocalHomeomorph

theorem local_biholomorphism_structure.local_homeomorph_V_chart (hl : main_multivariable_approximation.cauchy_integral_torus) (sh : covering_basic_properties) (hU : U.valid_branch_chart)
    (h : local_biholomorphism_structure U V) : IsLocalHomeomorph (V.Ω.domRestrict V.p) := by
  refine IsLocalHomeomorph.mk _ fun x => ?_
  obtain ⟨O, T, hO, hx, hT, hd, he⟩ := h.elim_2 sh hU x.2
  have ha : AnalyticAt ℂ T (U.p x) :=
    analyticAt_pi_iff.2 fun i => ((hl n O hO).1 _ (differentiableOn_pi.1 hT i)).1 _ hx
  have hs : HasStrictFDerivAt T ((fderiv ℂ T (U.p x)).toContinuousLinearEquivOfDetNeZero hd :
      complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation n) (U.p x) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ha.hasStrictFDerivAt
  obtain ⟨e, hxe, hee⟩ := h.local_homeomorph_from_chart_map hU x
  refine ⟨(e.trans (hs.toOpenPartialHomeomorph T)).restr {y : V.Ω | T (U.p y) = V.p y}, ⟨⟨hxe, ?_⟩, ?_⟩,
    fun y hy => ?_⟩
  · have := hs.mem_toOpenPartialHomeomorph_source
    rwa [mem_preimage, OpenPartialHomeomorph.symm_symm, ← hee]
  · exact mem_interior_iff_mem_nhds.2 (preimage_coe_mem_nhds_subtype.2 he)
  · have hy' : T (U.p y) = V.p y := interior_subset (s := {y : V.Ω | T (U.p y) = V.p y}) hy.2
    change V.p y = T (e y)
    rw [← hee]
    exact hy'.symm

theorem local_biholomorphism_structure.V_smoothness_of_coordinate (sh : covering_basic_properties) (hU : U.valid_branch_chart) (h : local_biholomorphism_structure U V) (j : Fin n) :
    V.holomorphic_on_chart fun x => U.p x j := by
  intro O τ hτ η hη
  obtain ⟨O', T, h_comap_bound, hx, hT, hd, he⟩ := h.elim_2 sh hU (hτ.2.2 η hη).1
  have ht : Tendsto τ (𝓝 η) (𝓝[V.Ω] (τ η)) := tendsto_nhdsWithin_iff.2
    ⟨hτ.2.1.continuousAt (hτ.1.mem_nhds hη), mem_of_superset (hτ.1.mem_nhds hη) fun ζ hζ => (hτ.2.2 ζ hζ).1⟩
  have hc : ContinuousAt (U.p ∘ τ) η :=
    (((sh n X U hU).1 _ (h.subset (hτ.2.2 η hη).1)).mono h.subset).tendsto.comp ht
  have hs : HasFDerivAt T ((fderiv ℂ T (U.p (τ η))).toContinuousLinearEquivOfDetNeZero hd :
      complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation n) ((U.p ∘ τ) η) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hT.differentiableAt (h_comap_bound.mem_nhds hx)).hasFDerivAt
  have hi : ∀ᶠ ζ in 𝓝 η, T ((U.p ∘ τ) ζ) = ζ := by
    filter_upwards [ht.eventually he, hτ.1.mem_nhds hη] with ζ h₁ h₂
    exact h₁.trans (hτ.2.2 ζ h₂).2
  exact (differentiableAt_pi.1 (hs.of_local_left_inverse hc hi).differentiableAt j).differentiableWithinAt

theorem local_biholomorphism_structure.V_smoothness_transfer (sh : covering_basic_properties) (hU : U.valid_branch_chart) (h : local_biholomorphism_structure U V) (hf : U.holomorphic_on_chart f) : V.holomorphic_on_chart f :=
  transfer_differentiability (is_local_section_restrict sh hU h.subset h.mem_nhdsWithin) rfl
    (fun j => h.V_smoothness_of_coordinate (U := U) sh hU j) (restrict_preserves_smooth h.subset hf)

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
