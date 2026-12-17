import Proofs.local_section_smoothness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.preconnectedness_and_covering_pullback
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem preconnected_of_locally_preconnected_dense {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsPreconnected A)
    (hBA : B ⊆ A) (hd : A ⊆ closure B) (h : ∀ x ∈ A, ∃ N ∈ 𝓝[A] x, IsPreconnected (N ∩ B)) : IsPreconnected B := by
  intro u v hu frame_derivative_formula huv ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨x, hx, h1, h2⟩ := isPreconnected_closed_iff.1 hA (closure (B ∩ u)) (closure (B ∩ v)) isClosed_closure
    isClosed_closure (by rwa [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 huv])
    ⟨a, hBA ha.1, subset_closure ha⟩ ⟨b, hBA hb.1, subset_closure hb⟩
  obtain ⟨N, hN, hc⟩ := h x hx
  obtain ⟨W, hW, h_size_component_2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 h1 W hW
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 h2 W hW
  obtain ⟨w, hw, hw'⟩ := hc u v hu frame_derivative_formula (inter_subset_right.trans huv)
    ⟨y, ⟨h_size_component_2 ⟨hy, hBA hy'.1⟩, hy'.1⟩, hy'.2⟩ ⟨z, ⟨h_size_component_2 ⟨hz, hBA hz'.1⟩, hz'.1⟩, hz'.2⟩
  exact ⟨w, hw.2, hw'⟩

theorem nonvanishing_set_preconnected_preconnectedness_and_covering_pullback {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {h : X → ℂ} (root_in_subfield : liouville_zero_set_property)
    (sh : covering_basic_properties) (hU : U.connected_branch_chart) (hh : U.monodromy_around_circle h) (h₀ : ∃ x ∈ U.Ω, h x ≠ 0) :
    IsPreconnected {x ∈ U.Ω | h x ≠ 0} := by
  have hd := ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected h hh h₀).1
  refine preconnected_of_locally_preconnected_dense hU.2.isPreconnected (sep_subset _ _) hd fun x hx => ?_
  obtain ⟨r, hr, σ, hσ, h_val_ge_one⟩ := local_section_through_point sh hU.1 hx
  have hN : σ '' ball (U.p x) r ∈ 𝓝[U.Ω] x := by
    have := image_mem_map (m := σ) (ball_mem_nhds (U.p x) hr)
    rwa [section_maps_nhdp_to_nhdp sh hU.1 hσ (mem_ball_self hr), h_val_ge_one] at this
  refine ⟨_, hN, ?_⟩
  have he : σ '' ball (U.p x) r ∩ {x ∈ U.Ω | h x ≠ 0} = σ '' {ξ ∈ ball (U.p x) r | (h ∘ σ) ξ ≠ 0} := by
    ext y
    constructor
    · rintro ⟨⟨ξ, hξ, rfl⟩, -, hy⟩
      exact ⟨ξ, ⟨hξ, hy⟩, rfl⟩
    · rintro ⟨ξ, ⟨hξ, hy⟩, rfl⟩
      exact ⟨⟨ξ, hξ, rfl⟩, (hσ.2.2 ξ hξ).1, hy⟩
  obtain ⟨W, hW, h_size_component_2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 (hd hx) W hW
  obtain ⟨ξ, hξ, rfl⟩ := h_size_component_2 ⟨hy, hy'.1⟩
  rw [he]
  exact (root_in_subfield n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hh _ _ hσ) ⟨ξ, hξ, hy'.2⟩).2.2.image σ
    (hσ.2.1.mono (sep_subset _ _))

theorem covering_map_preimage_closure_preconnectedness_and_covering_pullback {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {π : X' → X} {A B : Set X}
    (hπ : IsCoveringMapOn π A) (h : A ⊆ closure B) : π ⁻¹' A ⊆ closure (π ⁻¹' B) := by
  intro z hz
  have h1 := mem_closure_iff_frequently.1 (h hz)
  rw [← hπ.isLocalHomeomorphOn.map_nhds_eq hz, frequently_map] at h1
  exact mem_closure_iff_frequently.2 h1

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.preconnectedness_and_covering_pullback
