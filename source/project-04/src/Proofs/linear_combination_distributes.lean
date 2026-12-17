import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

theorem linear_combination_distributes_over_sum_lattice_approximation_construction_2 : linear_combination_distributes_over_sum_lattice_approximation_construction_3 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have h_k_exists_2 : uniform_random_variable (valuation_reduced_set p j ∘ E) := hE.comp (lift_map_is_injective hj)
  have hi' : Indep (valuation_reduced_set p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (valuation_reduced_set p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := h_k_exists_2.indep_exists_block hi'
  have hG := L.good j
  have Z_equiv : eqv_and_measurable_structure (evaluation_construction_data D η l j) := weighted_measure_well_defined fun _ => (measurable_bdd_above_condition.const 1).sub_2 (satisfies_probabilistic_independence_bounds_3 (p := p) η l).1
  obtain ⟨H_dominates_image, phi_satisfies_property, on, -⟩ := swap_sum_components ⟨hG.Z_equiv.phi_satisfies_property _ h_k_exists_2, (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties h_k_exists_2).on hB.ge⟩
    ⟨Z_equiv.phi_satisfies_property _ h_k_exists_2, (Z_equiv.eqv.holds_operator_norm_indicator_properties h_k_exists_2).on hB.ge⟩ ((hG.G_E_orthogonal_decomposition h h_k_exists_2).1.trans hB.top.symm)
  have keep := eval_adds_scaled_vector p hc' H_dominates_image (fun v => (orthogonal_complement_inner_zero H_dominates_image ⟨hG.Z_equiv.phi_satisfies_property _ h_k_exists_2, (hG.Z_equiv.eqv.holds_operator_norm_indicator_properties h_k_exists_2).on hB.ge⟩
    ⟨phi_satisfies_property, on⟩ ((hy v).sqrt_2 hZ')).1) α s
  simp only [reduction_structure_residue_map_module_structure.up, add2_comm (α • _), add2_comm (((k : ℝ≥0) * α) • _)]
  exact keep

end bounded_height_framework.E.lattice_approximation_construction
