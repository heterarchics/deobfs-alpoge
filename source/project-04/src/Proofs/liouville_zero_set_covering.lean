import Proofs.fiber_cardinality_section
import Proofs.holomorphic_nonvanishing_dense

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace holomorphic_local_sections

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem connected_component_membership (hU : U.valid_branch_chart) {x : X} (hx : x ∈ U.Ω) :
    structure_with_polynomial_data.connected_branch_chart ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩ := by
  have hK := connectedComponentIn_subset U.Ω x
  refine ⟨discriminant_nonvanishing_implies_covering hU.1 (fun y hy => hU.2.1 y (hK hy)) ((continuous_on_projection hU).mono hK) fun ξ hξ => ?_,
    isConnected_connectedComponentIn_iff.2 hx⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := local_bijection_on_discriminant_nonzero_holomorphic_local_sections hU hξ
  have key : ∀ i, ∀ ζ ∈ ball ξ r, ∀ ζ' ∈ ball ξ r, σ i ζ ∈ connectedComponentIn U.Ω x →
      σ i ζ' ∈ connectedComponentIn U.Ω x := fun i ζ hζ ζ' hζ' h => by
    rw [connectedComponentIn_eq h]
    refine ((convex_ball ξ r).isPreconnected.image _ (hσ i).1.2.1).subset_connectedComponentIn
      (mem_image_of_mem _ hζ) ?_ (mem_image_of_mem _ hζ')
    rintro _ ⟨z, hz, rfl⟩
    exact ((hσ i).1.2.2 z hz).1
  have := (hU.2.2.2 ξ).to_subtype
  refine ⟨{i : U.fiber_of_p ξ // σ i ξ ∈ connectedComponentIn U.Ω x}, inferInstance, ball ξ r, fun i => σ i, isOpen_ball,
    mem_ball_self hr, fun i => ⟨isOpen_ball, (hσ i).1.2.1, fun ζ hζ =>
      ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩⟩,
    fun i ζ hζ => (section_composition_eventually_identity hU (hσ i).1 hζ).filter_mono (nhdsWithin_mono _ hK),
    fun ζ hζ => ⟨fun i _ => ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩,
      fun i _ j _ h => Subtype.ext ((hb ζ hζ).injOn (mem_univ _) (mem_univ _) h), fun y hy => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := (hb ζ hζ).surjOn (show y ∈ U.fiber_of_p ζ from ⟨hK hy.1, hy.2⟩)
  exact ⟨⟨i, key i ζ hζ ξ (mem_ball_self hr) hy.1⟩, mem_univ _, rfl⟩

end holomorphic_local_sections

theorem liouville_zero_set_covering_properties : hypothesis_c_implies_d := by
  intro root_in_subfield n X _ U hU
  have hc : IsPreconnected {ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ U.Δ ≠ 0} := by
    obtain ⟨ξ, hξ⟩ := nonzero_polynomial_has_nonzero_point hU.1
    simpa using (root_in_subfield n univ _ isOpen_univ isPreconnected_univ (multivariate_polynomial_differentiable U.Δ).differentiableOn
      ⟨ξ, mem_univ _, hξ⟩).2.2
  have hd := fun ξ => holomorphic_local_sections.fiber_cardinality_on_discriminant_nonzero hU hc (ξ := ξ)
  refine ⟨holomorphic_local_sections.continuous_on_projection hU, hd, fun O => holomorphic_local_sections.simultaneous_bijection_on_convex_open hU hd,
    fun O σ h ξ => holomorphic_local_sections.section_composition_eventually_identity hU h, holomorphic_local_sections.holomorphic_iff_local_sections hU,
    fun f => holomorphic_local_sections.holomorphic_implies_continuous_holomorphic_local_sections hU, fun sym_implies f hf kernel_nonzero => ?_,
    fun x => holomorphic_local_sections.connected_component_membership hU⟩
  have h := holomorphic_local_sections.preconnected_nonvanishing_dense root_in_subfield hU sym_implies hf kernel_nonzero
  exact ⟨h, holomorphic_local_sections.zero_set_of_holomorphic_function_has_measure_zero root_in_subfield hU hf h⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
