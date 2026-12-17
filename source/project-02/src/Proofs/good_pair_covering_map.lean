import Proofs.local_section_smoothness
import Proofs.covering_map_trivialization
import Proofs.integral_section_cong

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.weighted_space_extension_and_good_pair
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ}

structure good_pair_structure_weighted_space_extension_and_good_pair (Y Z : structure_with_polynomial_data X n) (J : X → ℂ) : Prop where
  left : Y.valid_branch_chart
  right : Z.valid_branch_chart
  diff_at_zero_2 : ∃ h, Y.monodromy_around_circle h ∧ Z.Ω = {x ∈ Y.Ω | h x ≠ 0}
  dense : Y.Ω ⊆ closure Z.Ω
  null : volume (Y.p '' (Y.Ω \ Z.Ω)) = 0
  pull_composition_iff : ∀ f, (step_indicator_diff_orthogonal_pair_lattice_steps Y Z).monodromy_around_circle f ↔ Z.monodromy_around_circle f
  structure_diff_at_zero_3 : Z.monodromy_around_circle J
  jacobian_determinant_nonzero_valuation_derivation_height_inequality : ∀ x ∈ Z.Ω, J x ≠ 0
  val_eq_M_val : ∀ g : X → ℝ≥0∞, ContinuousOn g Z.Ω → Z.top_val g = Y.top_val fun x => ‖J x‖ₑ ^ 2 * g x

theorem continuous_on_sum_over_fibers {π : X' → X} {A : Set X} (hπ : IsCoveringMapOn π A)
    (hf : ∀ x ∈ A, (π ⁻¹' {x}).Finite) {g : X' → ℝ≥0∞} (hg : ContinuousOn g (π ⁻¹' A)) :
    ContinuousOn (fun x => ∑' z : π ⁻¹' {x}, g z) A := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, -⟩ := covering_map_on_local_trivialization hπ hb
  have : Fintype (π ⁻¹' {b}) := (hf b hb).fintype
  have hc : ContinuousOn (fun y => ∑ i, g (σ i y)) (A ∩ O) := continuousOn_finsetSum _ fun i _ =>
    hg.comp ((hσ.continuousOn i).mono inter_subset_right) fun y hy => by
      rw [mem_preimage, hσ.local_section_left_inverse i hy.2]
      exact hy.1
  rw [← continuousWithinAt_inter (hσ.isOpen.mem_nhds hbO)]
  exact hc.congr (fun y hy => tsum_bijection_reindex_ennreal (hσ.bijOn y hy.2) g) b ⟨hb, hbO⟩

theorem good_pair_pullback (sh : covering_basic_properties) (co : dual_map_properties) (ch : refinement_preserves_pullback) (cm : integral_change_of_variables_covering_map_analytic_foundations) {U V : structure_with_polynomial_data X n}
    {J : X → ℂ} {π : X' → X} (hU : U.connected_branch_chart) (h : U.graded_automorphism V J) (hπ : U.degree_d_covering π d) :
    good_pair_structure_weighted_space_extension_and_good_pair (U.pull π) (V.pull π) (J ∘ π) := by
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  obtain ⟨hπ', hd, hh, -⟩ := hc X' π d hπ
  obtain ⟨hU₁, -, hU₃, -, -, -, -, h_uniformity, -⟩ := co n X X' U π d hU.1 hπ
  obtain ⟨hV₁, -, hV₃, -, -, -, -, h_remainder_bound_2, -⟩ := co n X X' V π d hV.1 hπ'
  refine ⟨hU₁, hV₁, ?_, hd, ?_, hh, hV₃ J h.2.2.2.2.1.1, fun z hz => h.2.2.2.2.2.1 _ hz, fun g hg => ?_⟩
  · obtain ⟨u, hu, sym_implies, -⟩ := h.2.2.1
    exact ⟨u ∘ π, hU₃ u hu.1, congrArg (preimage π) sym_implies⟩
  · refine measure_mono_null ?_ (volume_of_set_difference_is_zero sh hU h)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨π z, hz, rfl⟩
  · rw [h_remainder_bound_2, h_uniformity, cm n X U V J hU h _
      (continuous_on_sum_over_fibers hπ'.1 (fun x hx => finite_of_encard_eq_coe (hπ'.2 x hx)) hg)]
    congr 1
    funext x
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Function.comp_apply, show π z = x from z.2]

namespace good_pair_structure_weighted_space_extension_and_good_pair
variable {Y Z : structure_with_polynomial_data X n} {J f g : X → ℂ}

theorem good_set_subset (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J) : Z.Ω ⊆ Y.Ω := by
  obtain ⟨u, -, hu⟩ := h.diff_at_zero_2
  exact hu ▸ sep_subset _ _

theorem V_smoothness_transfer (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J) (hf : Y.monodromy_around_circle f) : Z.monodromy_around_circle f := (h.pull_composition_iff f).1 (restrict_preserves_smooth h.good_set_subset hf)

theorem maps_to_zero (sh : covering_basic_properties) (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J) (hf : Y.monodromy_around_circle f) (h₀ : ∀ x ∉ Y.Ω, f x = 0)
    (hz : ∀ x ∈ Z.Ω, f x = 0) : f = 0 := by
  funext x
  by_cases hx : x ∈ Y.Ω
  · have hc : ContinuousWithinAt f Z.Ω x := ((sh n X Y h.left).2.2.2.2.2.1 f hf x hx).mono h.good_set_subset
    have hm := hc.mem_closure (h.dense hx) (t := {0}) hz
    simpa using hm
  · exact h₀ x hx

end good_pair_structure_weighted_space_extension_and_good_pair

theorem dim_preserved_by_mul {X : Type} {A B : Set (X → ℂ)} (u : X → ℂ) (hA : (Submodule.span ℂ A : Set (X → ℂ)) = A)
    (hB : (fun g => g * u) '' A = B) (hi : ∀ g ∈ A, g * u = 0 → g = 0) : dim B = dim A := by
  have hm : Submodule.span ℂ B = LinearMap.range ((LinearMap.mulRight ℂ u).domRestrict (Submodule.span ℂ A)) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← hB]
    rfl
  rw [dim, hm]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun g hg => Subtype.ext (hi g.1 ?_ hg))
  exact hA.subset g.2

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.weighted_space_extension_and_good_pair
