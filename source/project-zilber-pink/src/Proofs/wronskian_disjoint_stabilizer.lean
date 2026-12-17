import Proofs.asymptotic_prop_conditions
import Proofs.dense_subring_extension

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace prop_condition_on_n_up
open probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem wronskian_nonnegativity_and_disjoint_stabilizer (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    is_nonpositive_on_special_set (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) ∧
      renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι l} (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m))) := by
  have e : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) = module_map_teichmuller.height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds l) (m + 1) := by simp [closure_transfer_across_spans, module_map_teichmuller.height_inv_real_le_two]
  have Z_is_equivalence := S.G_satisfies_property ok.pf (le_refl (m + 1))
  rw [e, S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _), S.constructed_object_at_coordinate_equals_G ok.pf single_finsupp_is_initial_value le_rfl]
  exact ⟨Z_is_equivalence.valid_implies_well_formed _ teichmuller_nat_is_unit,
    (Z_is_equivalence.eqv.span_implies (teichmuller_nat_is_unit (ι := ι) (l := l))).indep_implies_determined (dep_on_indexed_element (Finset.mem_singleton_self _))⟩

theorem wronskian_membership_open_subset (hU : IsOpen U) (hI : U ⊆ support_interval p) (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : is_nonpositive_on_special_set (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) l)) ∧
      renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι l} (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) l)) :=
  ⟨(S.limit_has_two_properties ok (.inr (hyp_satisfies_property 1 l))).1, (main_result_dense_subring_extension_property p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem disjoint_finset_wronskian_relation {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') (N : filtration_pair W.M) (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I N.up)
    (hd' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I N.bounded_of_succ) {z : W.M.F} (hz : is_nonpositive_on_special_set z) (on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' z) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate N.up N.bounded_of_succ z := by
  rw [N.weight_inverse_exists.bilinear_form_tau_equivalence, inner_disjoint_support_zero hd.symm hz on hu, inner_disjoint_support_zero hd.symm hz on hd', add_zero]

end prop_condition_on_n_up

open probabilistic_independence_bounds prop_condition_on_n_up in
theorem prop_condition_on_n_up_holds : prop_condition_on_n_up := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({combined_selection p m ι 1} : Finset pair_index_type_entropy_decomposition_determinant) {combined_selection p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := wronskian_nonnegativity_and_disjoint_stabilizer S ok m ι 1
  have extract_witness_from_existential_bounded_field_degree_framework := wronskian_membership_open_subset S hU hI ok m ι 1
  have h_wronskian_nonneg_2 := wronskian_nonnegativity_and_disjoint_stabilizer S ok o ι 0
  have compact_uniform_bound_adjoint_nilpotent_bilinear := wronskian_membership_open_subset S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.weight_inverse_exists, N.weight_inverse_exists]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.weight_inverse_exists.mirror_point_n, N'.weight_inverse_exists.between_self⟩
    · exact ⟨disjoint_finset_wronskian_relation ne.symm N' h_wronskian_nonneg_2.2 compact_uniform_bound_adjoint_nilpotent_bilinear.2 bu.1 bu.2, disjoint_finset_wronskian_relation ne.symm N' h_wronskian_nonneg_2.2 compact_uniform_bound_adjoint_nilpotent_bilinear.2 extract_witness_from_existential_bounded_field_degree_framework.1 extract_witness_from_existential_bounded_field_degree_framework.2⟩
    · exact ⟨disjoint_finset_wronskian_relation ne N bu.2 extract_witness_from_existential_bounded_field_degree_framework.2 h_wronskian_nonneg_2.1 h_wronskian_nonneg_2.2, disjoint_finset_wronskian_relation ne N bu.2 extract_witness_from_existential_bounded_field_degree_framework.2 compact_uniform_bound_adjoint_nilpotent_bilinear.1 compact_uniform_bound_adjoint_nilpotent_bilinear.2⟩
    · exact ⟨N.weight_inverse_exists.mirror_point_n, N.weight_inverse_exists.between_self⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
