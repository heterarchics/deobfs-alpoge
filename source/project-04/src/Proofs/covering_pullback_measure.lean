import Proofs.pullback_preserves

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace covering_map_pullback

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : structure_with_polynomial_data X n} {π : X' → X}

theorem pull_finite_sum (hπ : U.degree_d_covering π d) {f : X' → ℂ} (hf : (U.pull π).holomorphic_on_chart f) :
    U.holomorphic_on_chart fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z := by
  intro O σ hσ ξ hξ
  have hx := (hσ.2.2 ξ hξ).1
  obtain ⟨W, τ, hW, hτ, -⟩ := covering_map_on_local_trivialization hπ.1 hx
  have : Fintype (π ⁻¹' {σ ξ}) := (finite_of_encard_eq_coe (hπ.2 _ hx)).fintype
  have h_comap_bound : IsOpen (O ∩ σ ⁻¹' W) := hσ.2.1.isOpen_inter_preimage hσ.1 hτ.isOpen
  have threshold_bound_2 : ∀ z, (U.pull π).local_section (O ∩ σ ⁻¹' W) (τ z ∘ σ) := fun z =>
    ⟨h_comap_bound, (hτ.continuousOn z).comp (hσ.2.1.mono inter_subset_left) fun ζ hζ => hζ.2, fun ζ hζ => by
      have e : π (τ z (σ ζ)) = σ ζ := hτ.local_section_left_inverse z hζ.2
      exact ⟨show π (τ z (σ ζ)) ∈ U.Ω from e.symm ▸ (hσ.2.2 ζ hζ.1).1,
        show U.p (π (τ z (σ ζ))) = ζ from e.symm ▸ (hσ.2.2 ζ hζ.1).2⟩⟩
  have hd : DifferentiableOn ℂ (fun ζ => ∑ z, f (τ z (σ ζ))) (O ∩ σ ⁻¹' W) :=
    DifferentiableOn.fun_sum fun z _ => hf _ _ (threshold_bound_2 z)
  have hd' : DifferentiableOn ℂ ((fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∘ σ) (O ∩ σ ⁻¹' W) :=
    hd.congr fun ζ hζ => finsum_bijection_reindex_add (hτ.bijOn _ hζ.2) f
  exact (hd'.differentiableAt (h_comap_bound.mem_nhds ⟨hξ, hW⟩)).differentiableWithinAt

omit [TopologicalSpace X] [TopologicalSpace X'] in
theorem pull_measure_sum (g : X' → ℝ≥0∞) : (U.pull π).top_val g = U.top_val fun x => ∑' z : π ⁻¹' {x}, g z := by
  refine lintegral_congr fun ξ => ?_
  rw [show (U.pull π).fiber_of_p ξ = ⋃ x ∈ U.fiber_of_p ξ, π ⁻¹' {x} from
    (biUnion_preimage_singleton π (U.fiber_of_p ξ)).symm]
  exact ENNReal.tsum_biUnion' (pairwiseDisjoint_fiber π _)

theorem pull_compose_degree (hπ : U.degree_d_covering π d) {X'' : Type} [TopologicalSpace X''] {ϖ : X'' → X'} {e : ℕ}
    (hϖ : (U.pull π).degree_d_covering ϖ e) : U.degree_d_covering (π ∘ ϖ) (e * d) := by
  have hf : ∀ x ∈ U.Ω, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx)
  refine ⟨covering_map_composition hπ.1 hf hϖ.1, fun x hx => ?_⟩
  rw [preimage_comp, encard_preimage_finite_fiber (hf x hx) (d := e) fun z hz => hϖ.2 z (show π z ∈ U.Ω from hz.symm ▸ hx),
    hπ.2 x hx, Nat.cast_mul]

end covering_map_pullback

theorem covering_d_implies_f_proof : covering_basic_implies_covering_pullback := by
  intro sh n X X' _ _ U π d hU hπ
  exact ⟨covering_map_pullback.pull_preserves_property_covering_map_pullback hU hπ, covering_map_pullback.pull_dimension_formula sh hU hπ, fun _ => covering_map_pullback.pullback_preserves_smooth hπ,
    fun _ => covering_map_pullback.pull_preserves_bounded hπ, fun _ => covering_map_pullback.pull_preserves_weight_bound hπ,
    fun _ => covering_map_pullback.pull_preserves_potential hπ, fun _ => covering_map_pullback.pull_finite_sum hπ, covering_map_pullback.pull_measure_sum,
    fun _ _ hd => covering_map_pullback.pull_preserves_divisor_condition hπ hd, fun _ _ _ _ => covering_map_pullback.pull_compose_degree hπ⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
