import Proofs.approximation_framework

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds bounded_height_framework.E

theorem local_implies_encoding_exists_proof : local_implies_encoding_exists := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds.existence_of_good_zmod_approximation (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem encoding_with_disjoint_auxiliary_set_proof : encoding_with_disjoint_auxiliary_set := by
  intro σ _ _ q _ Z I K π one_point_weighted_sum_probabilistic_independence_bounds hR
  obtain ⟨E₀, J, hd, h_disjoint_surj_3, left_kernel_of_one_minus_eps⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.setup_instance_with_nezero_nat (σ → ZMod q) (I ∪ K)
  have h_depends_on_union : DependsOn E₀ ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.is_implies_depends_on_independent_family_measure_3 left_kernel_of_one_minus_eps).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (one_point_weighted_sum_probabilistic_independence_bounds α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, one_point_weighted_sum_probabilistic_independence_bounds α⟩
  have left_right_mul : Loc fun ω α => Z α ω % (q : ℤ) := (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.iInf_mem_x l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_disjoint_surj_3.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.approximate_renaming_dependent h_depends_on_union hZc
    (ε := trace_sequence (e7_structure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniform_on_integer_interval q)) fun A => by
      rw [← map_equals_product_measure h_disjoint_surj_3, divergence_symmetric]
      have h := (abs_sub_le_iff.1 (abs_real_diff_le_total_variation (e7_structure.map fun ω α => ((E₀ ω α).val : ℤ))
        (e7_structure.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 left_right_mul) MeasurableSet.of_discrete] at h
      simpa [probability_x] using h
  have boolean_component_weight := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.depends_on_preserved_under_move hg h_depends_on_union
  refine ⟨fun α ω => loc_action g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ => Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (boolean_component_weight fun i hi => e i (by simpa using hi)) α,
    h_disjoint_surj_3.loc_action g, (density_monotone_equidistribution_zeta_properties_3 fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end bounded_height_framework.E.tree_node_tree_pullback_submodule
