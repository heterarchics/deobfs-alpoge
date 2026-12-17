module
public import Proofs.galois_filtration_valuation_ext
public import Proofs.convex_cone_partial_sums
public import Proofs.setoid_kernel_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.finite_step_range_condition.field_ext_property_implies {y : h.W.M.F} (hy : h.finite_step_range_condition y) : exists_renaming_stabilizer_probabilistic_independence_bounds_3 y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset pair_index_type_entropy_decomposition_determinant, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact exists_finite_index_realization (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, step_in_sub_implies_predicate fun t => ?_⟩
  have hm : y.step t ∈ Set.range y.step := ⟨t, rfl⟩
  exact finite_strict_complete_distance.mulSet_mono (membership_monotone_in_index_probabilistic_independence_bounds (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_3 (hf _ hm))

end additive_combinatorics_sieve.Field
