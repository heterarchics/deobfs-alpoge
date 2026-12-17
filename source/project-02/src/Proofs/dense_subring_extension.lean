import Proofs.dense_subring_character

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace hyp_one_meet_low
open probabilistic_independence_bounds low_filtration_decomposition conditional_lift_independence

variable {p m : ℕ}

theorem hyp_one_meet_low_eq_low_hyp_one_meet_low_2_2 (l : ℕ) : (hyp (1 : transfer_structure_congruence p m) l ⊓ low p m (l + 1) : bounded_val_structure p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem in_hyp_one {l k : ℕ} (hk : l + 1 ≤ k) : (single_finsupp_probabilistic_independence_bounds k : finsupp_zmod_p_pow p m) ∈ hyp (1 : transfer_structure_congruence p m) l := by
  rw [co_ideal_hyperplane_decomposition.mem_hyperplane_iff_eval_zero]
  simp [Finsupp.single_apply]
  omega

end hyp_one_meet_low

open probabilistic_independence_bounds low_filtration_decomposition conditional_lift_independence hyp_one_meet_low in
theorem main_result_dense_subring_extension_property : hyp_one_meet_low := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)
  set I₀ := variable_set_upto_n (p ^ (m + 1)) ι l
  set B := box_finset_sum (Finset.range l) fun k => S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds k : finsupp_zmod_p_pow p m))
  have h_cone_mem := co_in_cone S ok.pf (zmod_nat_indep (ι := ι) (m := m) l) lam
  have unit_generator_divisibility : DependsOn E ({combined_selection p m ι l} : Finset pair_index_type_entropy_decomposition_determinant) := depends_on_special_element (Finset.mem_singleton_self _)
  have le_power_sum_bound := partial_sum_support_and_property (fun k => co_in_cone S ok.pf (zmod_nat_indep (ι := ι) (m := m) k) lam) l
  have h_measurable_3 := norm_bound_on_truncated_submodule (ι := ι) S ok.pf (le_refl (low p m l))
  have union : variable_set_upto_n (p ^ (m + 1)) ι (l + 1) = {combined_selection p m ι l} ∪ I₀ := by
    rw [succ_union, Finset.union_comm]
    simp [mapped_finset_image]
    rfl
  have disjoint_spans_preserved : Disjoint ({combined_selection p m ι l} : Finset pair_index_type_entropy_decomposition_determinant) I₀ := by
    simpa [mapped_finset_image] using (disjoint_singleton_2 (ι := ι) (p ^ (m + 1)) l).symm
  have h_subset_union : I₀ ⊆ variable_set_upto_n (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_mono_support := (h_measurable_3.atom_in_empty_support (reindex_depends_on _)).mono h_subset_union
  have h_atom_support_mono := (le_power_sum_bound.2.atom_in_empty_support (reindex_depends_on _)).mono h_subset_union
  have h_empty_support := (support_inclusion_below_d (Nat.lt_succ_self l) h_cone_mem.2).atom_in_empty_support (reindex_depends_on _)
  have atom_empty_support := (satisfies_probabilistic_independence_bounds_2 (W := W) ⟨_, reindex_depends_on I₀⟩).atom_in_empty_support (reindex_depends_on I₀) |>.mono h_subset_union
  have swap := (pythagorean_independent_families (v_d_indep_complement (ι := ι) (m := m) l) zero_is_nonzero_element h_cone_mem.1 (by rw [midpoint_zero_left]; exact h_cone_mem.1)
    ((config_range_nonempty_closed _).1.zero) h_cone_mem.2 h_measurable_3 le_power_sum_bound.2).2.2
  rw [midpoint_zero_left, midpoint_zero_left] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) l) =
      S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E ⊞₂ lam • indexed_module_construction W {combined_selection p m ι l} := by
    rw [S.decomposition_2 ok (d := l + 1) fun k hk => in_hyp_one hk, hyp_one_meet_low_eq_low_hyp_one_meet_low_2_2, zeta_function_structure.weight_majorant_definition,
      S.sum_decomposition_at_l ok (Nat.lt_succ_self l), range,
      inf_add_assoc_with_span h_mono_support ((indexed_set_nonempty_closed _).1.box _ h_empty_support _ h_atom_support_mono), swap, sup_of_g_and_co_equals_scaled_module S ok.pf ok.le l,
      ← inf_add_assoc_with_span h_empty_support ((indexed_set_nonempty_closed _).1.smul lam _ atom_empty_support), ← smul_sup_x, outer_measure_decomposition disjoint_spans_preserved, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (indexed_set_nonempty_closed _).1.box _ (h_cone_mem.2.atom_in_empty_support unit_generator_divisibility) _ ((indexed_set_nonempty_closed _).1.smul lam _ (coordinate_projection_support.finite_set_is_measurable _))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
