import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.divisor_degree_identity
open valuation_derivation_degree.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendence_cone_data k F]

theorem threshold_count {D : valuation_finsupp_type k F} (hD : 2 * (genus_2 k F : ℤ) - 1 ≤ D.degree) :
    (bounded_dimension D : ℤ) + genus_2 k F = D.degree + 1 := by
  obtain ⟨ω, W, hW⟩ := exists_linear_map_extending_eval (k := k) (F := F)
  have c := hW.defect_bound_expression
  obtain ⟨t, ht, -⟩ := transcendence_cone_data.ex (k := k) (F := F)
  have d := c.degree_2.1
  have z : bounded_dimension (W - D) = 0 := by
    have : (W - D).degree < 0 := by simp; omega
    rw [bounded_dimension, (transcendental_valuation_approximation.transcendental_extension_transcendental_valuation_approximation_2.mk ht).negative_degree_divisor_is_bot this]
    simp
  have := c D
  rw [z] at this
  simpa using this

theorem approx {D E : valuation_finsupp_type k F} (hE : E ≤ D) (h : 2 * (genus_2 k F : ℤ) - 1 ≤ E.degree) {α : place_type_measure_minkowski_constructions k F → F}
    (hα : α ∈ bounded_functional_submodule D) : ∃ x ∈ bounded_element_submodule D, (α - fun _ => x) ∈ bounded_functional_submodule E := by
  have top := full_module_when_degree_matches (threshold_count h)
  have m : (⟨α, D, hα⟩ : valuation_module k F) ∈ projective_bounded_module E := top ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := mem_projective_bounded_iff.1 m
  refine ⟨f, ?_, hf⟩
  change (fun _ => f) ∈ bounded_functional_submodule D
  have e : (fun _ => f) = α - (α - fun _ => f) := by abel
  rw [e]
  exact sub_mem hα (bounded_mono_divisor hE hf)

end bounded_height_framework.filter_structure_shift_lift_convexity.divisor_degree_identity

namespace bounded_height_framework.filter_structure_shift_lift_convexity

theorem trivial_hypothesis_implies_linear_independence_vanishing (_h : prop_trivial) : combinatorial_structure_probabilistic_independence_bounds_2 := by
  intro K L _ _ _ _ _ _
  exact ⟨fun D hD => divisor_degree_identity.threshold_count hD, fun D E hE h α hα => divisor_degree_identity.approx hE h hα⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
