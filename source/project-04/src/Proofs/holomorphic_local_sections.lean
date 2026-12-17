import Proofs.analytic_function_algebra
import Proofs.covering_map_trivialization

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.holomorphic_local_sections
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem continuous_on_projection (hU : U.valid_branch_chart) : ContinuousOn U.p U.Ω := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  exact fun x => hU.2.2.1.continuousAt (hU.2.1 x x.2)

private theorem injective_mulVec_has_left_inverse (hU : U.valid_branch_chart) {x : X} (hx : x ∈ U.Ω) :
    ∃ τ : complex_vector_main_multivariable_approximation n → X, ∀ᶠ y in 𝓝[U.Ω] x, τ (U.p y) = y := by
  obtain ⟨O, τ, hO, hτ, e⟩ := covering_map_on_local_trivialization hU.2.2.1 (hU.2.1 x hx)
  have h := hτ.section_eventually_inverse ⟨⟨x, hx⟩, rfl⟩ hO
  rw [e] at h
  refine ⟨fun ζ => τ ⟨⟨x, hx⟩, rfl⟩ ζ, ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact h.mono fun y hy => congrArg Subtype.val hy.2

theorem section_composition_eventually_identity (hU : U.valid_branch_chart) {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (h : U.local_section O σ)
    {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x := by
  obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
  obtain ⟨τ, hτ⟩ := injective_mulVec_has_left_inverse hU hx
  have h1 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    simpa only [ContinuousWithinAt, hp] using continuous_on_projection hU _ hx
  have h2 := (analytic_on_tendsto h hξ).comp h1
  filter_upwards [hτ, h2.eventually hτ, h1.eventually (h.1.mem_nhds hξ)] with x e e' hO
  rw [Function.comp_apply, (h.2.2 _ hO).2] at e'
  exact e'.symm.trans e

theorem local_bijection_on_discriminant_nonzero_holomorphic_local_sections (hU : U.valid_branch_chart) {ξ : complex_vector_main_multivariable_approximation n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : U.fiber_of_p ξ → complex_vector_main_multivariable_approximation n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.local_section (ball ξ r) (σ i) ∧ σ i ξ = i) ∧
        ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.fiber_of_p ζ) := by
  obtain ⟨O, τ, h_ball_exists, hτ, e⟩ := covering_map_on_local_trivialization hU.2.2.1 hξ
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hτ.isOpen.inter (mv_polynomial_nonzero_set_open U.Δ)) ξ ⟨h_ball_exists, hξ⟩
  let j : U.fiber_of_p ξ → U.Ω.domRestrict U.p ⁻¹' {ξ} := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
  have hs : ∀ i, U.local_section (ball ξ r) fun ζ => τ (j i) ζ := fun i =>
    ⟨isOpen_ball, continuous_subtype_val.comp_continuousOn ((hτ.continuousOn _).mono fun _ hζ => (hb hζ).1),
      fun ζ hζ => ⟨(τ (j i) ζ).2, hτ.local_section_left_inverse _ (hb hζ).1⟩⟩
  refine ⟨r, hr, fun i ζ => τ (j i) ζ, fun ζ hζ => (hb hζ).2, fun i => ⟨hs i, congrArg Subtype.val (e (j i))⟩,
    fun ζ hζ => ⟨fun i _ => (hs i).2.2 ζ hζ, fun i _ i' _ hi => ?_, fun x hx => ?_⟩⟩
  · have := (hτ.bijOn ζ (hb hζ).1).injOn (mem_univ (j i)) (mem_univ (j i')) (Subtype.ext hi)
    exact Subtype.ext (congrArg (fun y => y.1.1) this)
  · obtain ⟨i, -, hi⟩ := (hτ.bijOn ζ (hb hζ).1).surjOn (show (⟨x, hx.1⟩ : U.Ω) ∈ _ from hx.2)
    exact ⟨⟨i.1.1, i.1.2, i.2⟩, mem_univ _, congrArg Subtype.val hi⟩

theorem holomorphic_iff_local_sections (hU : U.valid_branch_chart) (f : X → ℂ) : U.holomorphic_on_chart f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.local_section O σ ∧ U.p x ∈ O ∧
    σ (U.p x) = x ∧ DifferentiableOn ℂ (f ∘ σ) O := by
  constructor
  · intro hf x hx
    obtain ⟨r, hr, σ, -, hσ, -⟩ := local_bijection_on_discriminant_nonzero_holomorphic_local_sections hU (hU.2.1 x hx)
    obtain ⟨hs, e⟩ := hσ ⟨x, hx, rfl⟩
    exact ⟨_, _, hs, mem_ball_self hr, e, hf _ _ hs⟩
  · intro H O σ h ξ hξ
    obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
    obtain ⟨O', σ', h', h_comap_bound, e, hd⟩ := H _ hx
    rw [hp] at h_comap_bound e
    have h1 := section_composition_eventually_identity hU h' h_comap_bound
    rw [e] at h1
    refine ((hd.differentiableAt (h'.1.mem_nhds h_comap_bound)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(analytic_on_tendsto h hξ).eventually h1, h.1.mem_nhds hξ] with ζ hζ hO
    rw [(h.2.2 ζ hO).2] at hζ
    simp only [Function.comp_apply, hζ]

theorem holomorphic_implies_continuous_holomorphic_local_sections (hU : U.valid_branch_chart) {f : X → ℂ} (hf : U.holomorphic_on_chart f) : ContinuousOn f U.Ω := by
  intro x hx
  obtain ⟨O, σ, h, hO, e, hd⟩ := (holomorphic_iff_local_sections hU f).1 hf x hx
  have h1 := section_composition_eventually_identity hU h hO
  rw [e] at h1
  have h2 := (hd.continuousOn.continuousAt (h.1.mem_nhds hO)).comp_continuousWithinAt (continuous_on_projection hU x hx)
  refine h2.congr_of_eventuallyEq (h1.mono fun y hy => ?_) ?_
  · simp only [Function.comp_apply, hy]
  · simp only [Function.comp_apply, e]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.holomorphic_local_sections
