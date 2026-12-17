import Proofs.discriminant_local_sections
import Proofs.covering_map_trivialization
import Proofs.slice_polynomial_eval

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace slice_discriminant_transfer

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X (n + 1)} {a : complex_vector_main_multivariable_approximation (n + 1)}

theorem slice_discriminant_nonzero_ae (root_in_subfield : liouville_zero_set_property) (hU : U.valid_branch_chart) : ∀ᵐ a : complex_vector_main_multivariable_approximation (n + 1), (U.slice a).Δ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := nonzero_polynomial_has_nonzero_point hU.1
  have hd : Differentiable ℂ fun a : complex_vector_main_multivariable_approximation (n + 1) => MvPolynomial.eval (unit_graph_submodule a (Fin.tail ξ)) U.Δ :=
    (multivariate_polynomial_differentiable U.Δ).comp (cons_polynomial_eval_differentiable_second _)
  have h0 := (root_in_subfield (n + 1) univ _ isOpen_univ isPreconnected_univ hd.differentiableOn
    ⟨Pi.single 0 (ξ 0), mem_univ _, by rwa [cons_polynomial_eval_single_zero_recovers]⟩).2.1
  refine measure_mono_null (fun a ha => ?_) h0
  have ha' : (U.slice a).Δ = 0 := not_not.1 ha
  refine ⟨mem_univ _, ?_⟩
  rw [← slice_discriminant_eval_covering_map_analytic_foundations, ha', map_zero]

theorem slice_property_from_discriminant (sh : covering_basic_properties) (hU : U.valid_branch_chart) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).valid_branch_chart := by
  obtain ⟨hp, -, -, hloc, -⟩ := sh _ X U hU
  have hsub : (U.slice a).Ω ⊆ U.Ω := fun x hx => hx.1
  have hg : Continuous (unit_graph_submodule a) := (cons_polynomial_eval_differentiable_first a).continuous
  refine discriminant_nonvanishing_implies_covering ha (fun x hx => ?_) ?_ fun z hz => ?_
  · rw [slice_discriminant_eval_covering_map_analytic_foundations, ((slice_domain_characterization U a x).1 hx).2]
    exact hU.2.1 x hx.1
  · exact continuousOn_pi.2 fun i => (continuousOn_pi.1 hp i.succ).mono hsub
  · rw [slice_discriminant_eval_covering_map_analytic_foundations] at hz
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := local_bijection_near_nonzero_discriminant sh hU hz
    refine ⟨Fin U.max_fiber_cardinality, inferInstance, unit_graph_submodule a ⁻¹' ball (unit_graph_submodule a z) r, fun i => σ i ∘ unit_graph_submodule a,
      isOpen_ball.preimage hg, mem_ball_self hr, fun i => slice_preserves_covering_map_analytic_foundations U a (hσ i), fun i ζ hζ => ?_,
      fun ζ hζ => ?_⟩
    · filter_upwards [nhdsWithin_mono _ hsub (hloc _ _ (hσ i) _ hζ), self_mem_nhdsWithin] with x hx hx'
      rw [Function.comp_apply, ((slice_domain_characterization U a x).1 hx').2, hx]
    · rw [slice_commutes]
      exact hb _ hζ

theorem slice_invariant_from_discriminant (sh : covering_basic_properties) (hU : U.valid_branch_chart) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).max_fiber_cardinality = U.max_fiber_cardinality := by
  obtain ⟨z, hz⟩ := nonzero_polynomial_has_nonzero_point ha
  rw [← (sh _ X _ (slice_property_from_discriminant sh hU ha)).2.1 z hz, slice_commutes]
  exact (sh _ X U hU).2.1 _ (by rwa [slice_discriminant_eval_covering_map_analytic_foundations] at hz)

end slice_discriminant_transfer

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
