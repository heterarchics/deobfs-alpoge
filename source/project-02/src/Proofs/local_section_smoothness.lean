import Proofs.discriminant_local_sections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V W Z : structure_with_polynomial_data X n} {f g J : X → ℂ}

def is_local_section (W : structure_with_polynomial_data X n) : Prop :=
  ∀ x ∈ W.Ω, ∃ O σ, W.local_section O σ ∧ W.p x ∈ O ∧ ∀ᶠ y in 𝓝[W.Ω] x, σ (W.p y) = y

theorem is_local_section_of_valid (sh : covering_basic_properties) (hU : U.valid_branch_chart) : is_local_section U := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := local_section_through_point sh hU hx
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  exact ⟨_, σ, hσ, mem_ball_self hr, by rwa [e] at h⟩

theorem is_local_section_restrict (sh : covering_basic_properties) (hU : U.valid_branch_chart) (hs : V.Ω ⊆ U.Ω) (ho : ∀ x ∈ V.Ω, V.Ω ∈ 𝓝[U.Ω] x) :
    is_local_section (step_indicator_diff_orthogonal_pair_lattice_steps U V) := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := local_section_through_point sh hU (hs hx)
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  have hm : σ ⁻¹' V.Ω ∈ 𝓝 (U.p x) := by
    rw [← mem_map, section_maps_nhdp_to_nhdp sh hU hσ (mem_ball_self hr), e]
    exact ho x hx
  rw [e] at h
  refine ⟨ball (U.p x) r ∩ interior (σ ⁻¹' V.Ω), σ, ⟨isOpen_ball.inter isOpen_interior,
    hσ.2.1.mono inter_subset_left, fun ξ hξ => ⟨mem_preimage.1 (interior_subset hξ.2), (hσ.2.2 ξ hξ.1).2⟩⟩,
    ⟨mem_ball_self hr, mem_interior_iff_mem_nhds.2 hm⟩, h.filter_mono (nhdsWithin_mono _ hs)⟩

theorem transfer_differentiability (hW : is_local_section W) (sym_implies : Z.Ω = W.Ω) (hp : ∀ j, Z.monodromy_around_circle fun x => W.p x j)
    (hf : W.monodromy_around_circle f) : Z.monodromy_around_circle f := by
  intro O τ hτ ξ hξ
  have hO := hτ.1.mem_nhds hξ
  obtain ⟨O', σ, hσ, hx, h⟩ := hW (τ ξ) (sym_implies ▸ (hτ.2.2 ξ hξ).1)
  have ht : Tendsto τ (𝓝 ξ) (𝓝[W.Ω] (τ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt hO, mem_of_superset hO fun ζ hζ => sym_implies ▸ (hτ.2.2 ζ hζ).1⟩
  have hq : DifferentiableAt ℂ (fun ζ => W.p (τ ζ)) ξ :=
    differentiableAt_pi.2 fun j => (hp j O τ hτ).differentiableAt hO
  have hc := ((hf O' σ hσ).differentiableAt (hσ.1.mem_nhds hx)).comp ξ hq
  refine (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ht.eventually h] with ζ hζ
  simp only [Function.comp_apply, hζ]

theorem restrict_preserves_smooth (hs : V.Ω ⊆ U.Ω) (hf : U.monodromy_around_circle f) : (step_indicator_diff_orthogonal_pair_lattice_steps U V).monodromy_around_circle f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hs (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

theorem pullback_preserves_smooth {X' : Type} [TopologicalSpace X'] {π : X' → X} (hπ : ContinuousOn π (π ⁻¹' W.Ω)) (hf : W.monodromy_around_circle f) :
    (W.pull π).monodromy_around_circle (f ∘ π) := fun O σ hσ =>
  hf O (π ∘ σ) ⟨hσ.1, hπ.comp hσ.2.1 fun ξ hξ => (hσ.2.2 ξ hξ).1, hσ.2.2⟩

theorem nonzero_locally (sh : covering_basic_properties) (hU : U.valid_branch_chart) (hf : U.monodromy_around_circle f) {x : X} (hx : x ∈ U.Ω)
    (h : f x ≠ 0) : {y ∈ U.Ω | f y ≠ 0} ∈ 𝓝[U.Ω] x := by
  exact inter_mem self_mem_nhdsWithin
    ((((sh n X U hU).2.2.2.2.2.1 f hf) x hx).eventually (isOpen_ne.mem_nhds h))

theorem nonzero_intersection (sh : covering_basic_properties) (hU : U.connected_branch_chart) (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g)
    (hf₀ : ∃ x ∈ U.Ω, f x ≠ 0) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) : ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨x, hx, h⟩ := hg₀
  have hc := ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected f hf hf₀).1 hx
  obtain ⟨S, hS, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (nonzero_locally sh hU.1 hg hx h)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hc S hS
  exact ⟨y, hy'.1, hy'.2, (hsub ⟨hy, hy'.1⟩).2⟩

theorem finite_nonzero_intersection (sh : covering_basic_properties) (hU : U.connected_branch_chart) {ι : Type} [Finite ι] {F : ι → X → ℂ}
    (hF : ∀ i, U.monodromy_around_circle (F i)) (h₀ : ∀ i, ∃ x ∈ U.Ω, F i x ≠ 0) : ∃ x ∈ U.Ω, ∀ i, F i x ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ x ∈ U.Ω, ∏ i ∈ s, F i x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hU.2.nonempty.imp fun x hx => ⟨hx, by simp⟩
    | insert i s hi ih =>
      obtain ⟨x, hx, h⟩ := nonzero_intersection sh hU (hF i) (analytic_on_finprod fun j _ => hF j) (h₀ i) ih
      exact ⟨x, hx, by rw [Finset.prod_insert hi]; exact mul_ne_zero h.1 h.2⟩
  obtain ⟨x, hx, h⟩ := key Finset.univ
  exact ⟨x, hx, fun i => Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)⟩

theorem refinement_domain_subset (h : U.graded_automorphism V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨g, -, e, -⟩ := h.2.2.1
  exact e ▸ sep_subset _ _

theorem refinement_open_in_parent (sh : covering_basic_properties) (hU : U.valid_branch_chart) (h : U.graded_automorphism V J) {x : X} (hx : x ∈ V.Ω) :
    V.Ω ∈ 𝓝[U.Ω] x := by
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact nonzero_locally sh hU hg.1 hx.1 hx.2

theorem refinement_coordinate_smooth (h : U.graded_automorphism V J) (i : Fin n) : (step_indicator_diff_orthogonal_pair_lattice_steps U V).monodromy_around_circle fun x => V.p x i := by
  have hs := refinement_domain_subset h
  obtain ⟨g, hg, e, hi⟩ := h.2.2.1
  obtain ⟨f, hf, hfg⟩ := hi i
  have kernel_nonzero : ∀ x ∈ V.Ω, g x ≠ 0 := fun x hx => (e.subset hx).2
  refine analytic_on_congr (analytic_on_mul (restrict_preserves_smooth hs hf.1) (analytic_on_inv (restrict_preserves_smooth hs hg.1) kernel_nonzero)) fun x hx => ?_
  exact (mul_inv_eq_iff_eq_mul₀ (kernel_nonzero x hx)).2 (hfg x hx).symm

theorem refinement_domain_in_closure (sh : covering_basic_properties) (hU : U.connected_branch_chart) (h : U.graded_automorphism V J) :
    U.Ω ⊆ closure V.Ω := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).1

theorem volume_of_set_difference_is_zero (sh : covering_basic_properties) (hU : U.connected_branch_chart) (h : U.graded_automorphism V J) :
    volume (U.p '' (U.Ω \ V.Ω)) = 0 := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  refine measure_mono_null (image_mono fun y hy => ?_)
    ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).2
  exact ⟨hy.1, by_contra fun kernel_nonzero => hy.2 ⟨hy.1, kernel_nonzero⟩⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
