import Proofs.approximation_framework

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds bounded_height_framework.E

theorem local_implies_encoding_exists_proof : local_implies_encoding_exists := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds.exists_mod_mismatch_lower_bound (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem encoding_with_disjoint_auxiliary_set_proof : encoding_with_disjoint_auxiliary_set := by
  intro σ _ _ q _ Z I K π morphism_evaluation_at_points hR
  obtain ⟨E₀, J, hd, h_disjoint_surj_2, left_kernel_of_one_minus_eps⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_disjoint_surjective_is (σ → ZMod q) (I ∪ K)
  have h_depends_on_union : DependsOn E₀ ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.is_implies_depends_on_independent_family_measure_2 left_kernel_of_one_minus_eps).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (morphism_evaluation_at_points α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, morphism_evaluation_at_points α⟩
  have cross_ratio_gamma_order_cross_ratio : Loc fun ω α => Z α ω % (q : ℤ) := (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.Sub_prod l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_disjoint_surj_2.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.approximate_renaming h_depends_on_union hZc
    (ε := total_variation_distance (well_typed_assignment.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniform_on_integer_interval q)) fun A => by
      rw [← zmod_val_measure_pi h_disjoint_surj_2, total_variation_symm]
      have h := (abs_sub_le_iff.1 (total_variation_bounds_set_diff (well_typed_assignment.map fun ω α => ((E₀ ω α).val : ℤ))
        (well_typed_assignment.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 cross_ratio_gamma_order_cross_ratio) MeasurableSet.of_discrete] at h
      simpa [probability_x] using h
  have boolean_component_weight := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.rename_preserves_depends_on hg h_depends_on_union
  refine ⟨fun α ω => loc_rename g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ => Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (boolean_component_weight fun i hi => e i (by simpa using hi)) α,
    h_disjoint_surj_2.loc_rename g, (prob_mono_modular_update_probability fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end bounded_height_framework.E.tree_node_tree_pullback_submodule
