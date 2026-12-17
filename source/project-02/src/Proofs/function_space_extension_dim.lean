import Proofs.weighted_function_extension

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.weighted_space_extension_and_good_pair
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : structure_with_polynomial_data X n} {J f : X → ℂ} {φ : X → ℝ}

theorem good_pair_structure_weighted_space_extension_and_good_pair.exists_extension_agreeing_on_subset (sh : covering_basic_properties) (rem : covering_analytic_extension) (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.bounded_function_subalgebra φ) : ∃ g ∈ Y.bounded_function_subalgebra φ, EqOn g f Z.Ω := by
  obtain ⟨hf₁, -, C, hC⟩ := hf
  obtain ⟨G, hG, hG₀, hGf⟩ := h.extension_with_pointwise_bound sh rem hf₁ hφ hC
  refine ⟨G, ⟨hG, hG₀, C, fun x hx => ?_⟩, hGf⟩
  have c₁ : ContinuousOn (fun y => ‖G y‖ ^ 2) Y.Ω := ((sh n X Y h.left).2.2.2.2.2.1 G hG).norm.pow 2
  have c₂ : ContinuousOn (fun y => C * Real.exp (φ y)) Y.Ω := continuousOn_const.mul hφ.rexp
  exact ContinuousWithinAt.closure_le (h.dense hx) ((c₁ x hx).mono h.good_set_subset) ((c₂ x hx).mono h.good_set_subset)
    fun y hy => by rw [hGf hy]; exact hC y hy

theorem good_pair_structure_weighted_space_extension_and_good_pair.dimension_equality_of_function_spaces (sh : covering_basic_properties) (upper_half_digit : covering_measure_properties) (rem : covering_analytic_extension) (h : good_pair_structure_weighted_space_extension_and_good_pair Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.bounded_function_subalgebra φ) = dim (Y.bounded_function_subalgebra φ) := by
  have on : ∀ g : X → ℂ, EqOn g (g * Z.Ω.indicator 1) Z.Ω := fun g x hx => by simp [hx]
  have off : ∀ g : X → ℂ, ∀ x ∉ Z.Ω, (g * Z.Ω.indicator 1 : X → ℂ) x = 0 := fun g x hx => by simp [hx]
  refine dim_preserved_by_mul (Z.Ω.indicator 1) ((upper_half_digit n X Y h.left).2.2.1 φ) (Subset.antisymm ?_ fun f hf => ?_) ?_
  · rintro _ ⟨g, ⟨hg, -, C, hC⟩, rfl⟩
    exact ⟨analytic_on_congr (h.V_smoothness_transfer hg) (on g), off g, C, fun x hx => by simpa [hx] using hC x (h.good_set_subset hx)⟩
  · obtain ⟨g, hg, e⟩ := h.exists_extension_agreeing_on_subset sh rem hφ hf
    refine ⟨g, hg, funext fun x => ?_⟩
    by_cases hx : x ∈ Z.Ω
    · exact (on g hx).symm.trans (e hx)
    · exact (off g x hx).trans (hf.2.1 x hx).symm
  · exact fun g hg e => h.maps_to_zero sh hg.1 hg.2.1 fun x hx => (on g hx).trans (congrFun e x)

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.weighted_space_extension_and_good_pair
