import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

theorem linear_combination_distributes_over_sum_lattice_approximation_construction_2 : linear_combination_distributes_over_sum_lattice_approximation_construction_3 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have h_k_exists_3 : proper_analytic_action_data (truncated_composition_in_kernel p j ∘ E) := hE.comp (reduction_injective_probabilistic_independence_bounds hj)
  have hi' : Indep (truncated_composition_in_kernel p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (truncated_composition_in_kernel p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := h_k_exists_3.dep_surjective_index hi'
  have hG := L.good j
  have Z_is_equivalence : eqv_and_measurable_structure (local_chart_structure_nonvanishing_interpolation D η l j) := weight_family_is_admissible fun _ => (measurable_bdd_above_on_Ico.const 1).sub_2 (indicator_measure_property (p := p) η l).1
  obtain ⟨weight_inverse_exists, valid_implies_well_formed, on, -⟩ := swap_sum_components ⟨hG.Z_is_equivalence.valid_implies_well_formed _ h_k_exists_3, (hG.Z_is_equivalence.eqv.span_implies h_k_exists_3).on hB.ge⟩
    ⟨Z_is_equivalence.valid_implies_well_formed _ h_k_exists_3, (Z_is_equivalence.eqv.span_implies h_k_exists_3).on hB.ge⟩ ((hG.G_decomposition_and_orthogonality h h_k_exists_3).1.trans hB.top.symm)
  have keep := weighted_sum_add_scalar_shift p hc' weight_inverse_exists (fun v => (orthogonal_in_cone_inner_product_zero weight_inverse_exists ⟨hG.Z_is_equivalence.valid_implies_well_formed _ h_k_exists_3, (hG.Z_is_equivalence.eqv.span_implies h_k_exists_3).on hB.ge⟩
    ⟨valid_implies_well_formed, on⟩ ((hy v).identity_lift_in_equivalence_class hZ')).1) α s
  simp only [divisibility_structure.up, op_commutativity (α • _), op_commutativity (((k : ℝ≥0) * α) • _)]
  exact keep

end bounded_height_framework.E.lattice_approximation_construction
