import Proofs.witt_vector_basis_decomp

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure)

namespace equality_from_valuation_closeness

theorem ultrametric_separation {L : Type} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (h : witt_congruence_pair x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end equality_from_valuation_closeness

theorem cancellation_in_additive_congruence_witt_vector_advanced_properties_2 : equality_from_valuation_closeness := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk transitive_via h
  obtain ⟨o₁, orthogonality_pair, -, order_bound, h_support_bound_2⟩ := S.exists_ordering_with_property (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, orthogonal_pair_2, -, h_support_bound_4, -⟩ := S.exists_ordering_with_property (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m) j) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) :=
    fun j hj => (S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _)).trans (S.constructed_object_at_coordinate_equals_G ok.pf single_finsupp_is_initial_value hj)
  have atom_empty_support_2 : ∀ j ≤ m + 1, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m))) := by
    intro j hj
    have := ((S.G_satisfies_property ok.pf hj).eqv.span_implies (teichmuller_nat_is_unit (ι := ι) (l := i))).on span_is_element.ge
    simpa [probabilistic_independence_bounds.partition_block.is_pull_family, probabilistic_independence_bounds.partition_block.image_finset_under_embedding_dense_module_evaluation] using this
  have top : S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) :=
    (congrArg _ (succ_eq_span_singleton_module_map_teichmuller_3 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : filtration_pair W.M := ⟨_, o₁, orthogonality_pair⟩
  let n₂ : filtration_pair W.M := ⟨_, o₂, orthogonal_pair_2⟩
  obtain ⟨x₁, y₁⟩ := transitive_via n₁ (atom_empty_support_2 _ le_rfl) order_bound
  obtain ⟨x₂, y₂⟩ := transitive_via n₂ (atom_empty_support_2 _ hk) h_support_bound_4
  have base : witt_congruence_pair (x ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i)))
      (y ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p m)) ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) (theta_specialization ι (single_finsupp_probabilistic_independence_bounds i))) 0 := by
    rw [h]
    exact witt_congruence_pair.identity_2 _ le_rfl
  have lift_lower_bound_lift_bound_transfer := witt_congruence_pair.of_stab orthogonality_pair (orthogonality_pair.between_add_closed x₁ (h_support_bound_2 k hk)) (orthogonality_pair.between_add_closed y₁ (h_support_bound_2 k hk)) base
  exact equality_from_valuation_closeness.ultrametric_separation (lift_lower_bound_lift_bound_transfer.of_stab orthogonal_pair_2 x₂ y₂)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
