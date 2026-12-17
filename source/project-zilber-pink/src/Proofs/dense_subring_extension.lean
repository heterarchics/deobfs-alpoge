import Proofs.dense_subring_character

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace hyp_one_meet_low
open probabilistic_independence_bounds low_filtration_decomposition conditional_lift_independence

variable {p m : ℕ}

theorem hyp_one_meet_low_eq_low_hyp_one_meet_low_2_2 (l : ℕ) : (hyp (1 : transfer_structure_congruence p m) l ⊓ low p m (l + 1) : theta_function_properties_trace_identities_and_valuation_bounds p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem in_hyp_one {l k : ℕ} (hk : l + 1 ≤ k) : (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m) ∈ hyp (1 : transfer_structure_congruence p m) l := by
  rw [co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero]
  simp [Finsupp.single_apply]
  omega

end hyp_one_meet_low

open probabilistic_independence_bounds low_filtration_decomposition conditional_lift_independence hyp_one_meet_low in
theorem main_result_dense_subring_extension_property : hyp_one_meet_low := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := theta_specialization ι (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m)
  set I₀ := character_set_range (p ^ (m + 1)) ι l
  set B := span_of_finset_pairwise (Finset.range l) fun k => S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds k : localization_at_prime_derivation_existence_localization p m))
  have h_cone_mem_2 := co_output_in_cone S ok.pf (teichmuller_nat_is_unit (ι := ι) (m := m) l) lam
  have unit_generator_divisibility : DependsOn E ({combined_selection p m ι l} : Finset pair_index_type_entropy_decomposition_determinant) := dep_on_indexed_element (Finset.mem_singleton_self _)
  have le_power_sum_bound := partial_sum_independence_and_support (fun k => co_output_in_cone S ok.pf (teichmuller_nat_is_unit (ι := ι) (m := m) k) lam) l
  have h_measurable_4 := support_of_filtration_element (ι := ι) S ok.pf (le_refl (low p m l))
  have union : character_set_range (p ^ (m + 1)) ι (l + 1) = {combined_selection p m ι l} ∪ I₀ := by
    rw [filtration_succ_union, Finset.union_comm]
    simp [image_finset_under_embedding_independent_family_triangular_decomposition]
    rfl
  have disjoint_spans_preserved : Disjoint ({combined_selection p m ι l} : Finset pair_index_type_entropy_decomposition_determinant) I₀ := by
    simpa [image_finset_under_embedding_independent_family_triangular_decomposition] using (filtration_parts_disjoint (ι := ι) (p ^ (m + 1)) l).symm
  have h_subset_union : I₀ ⊆ character_set_range (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_mono_support := (h_measurable_4.indep_implies_determined (depends_on_projection _)).mono h_subset_union
  have h_atom_support_mono := (le_power_sum_bound.2.indep_implies_determined (depends_on_projection _)).mono h_subset_union
  have h_empty_support := (support_in_span_below_d (Nat.lt_succ_self l) h_cone_mem_2.2).indep_implies_determined (depends_on_projection _)
  have atom_empty_support := (W_Z_satisfies_predicate (W := W) ⟨_, depends_on_projection I₀⟩).indep_implies_determined (depends_on_projection I₀) |>.mono h_subset_union
  have swap := (pythagorean_indep_families (v_d_indep_from_filtration (ι := ι) (m := m) l) zero_is_in_cone h_cone_mem_2.1 (by rw [midpoint_zero_left]; exact h_cone_mem_2.1)
    ((fixed_set_of_cocycle_nonempty_closed _).1.zero) h_cone_mem_2.2 h_measurable_4 le_power_sum_bound.2).2.2
  rw [midpoint_zero_left, midpoint_zero_left] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) l) =
      S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E ⊞₂ lam • indexed_module_construction W {combined_selection p m ι l} := by
    rw [S.limit_equals_stabilized_sum ok (d := l + 1) fun k hk => in_hyp_one hk, hyp_one_meet_low_eq_low_hyp_one_meet_low_2_2, zeta_measure_structure.weight_majorant_definition,
      S.coefficient_split_at_index ok (Nat.lt_succ_self l), range,
      frechet_sum_assoc_with_scaled h_mono_support ((indexed_fixed_set_nonempty_closed _).1.box _ h_empty_support _ h_atom_support_mono), swap, low_plus_co_equals_scaled_module S ok.pf ok.le l,
      ← frechet_sum_assoc_with_scaled h_empty_support ((indexed_fixed_set_nonempty_closed _).1.smul lam _ atom_empty_support), ← box_equivariant, I_decomposition disjoint_spans_preserved, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (indexed_fixed_set_nonempty_closed _).1.box _ (h_cone_mem_2.2.indep_implies_determined unit_generator_divisibility) _ ((indexed_fixed_set_nonempty_closed _).1.smul lam _ (coordinate_projection_support.indexed_family_in_target_set _))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
