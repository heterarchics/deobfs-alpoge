import Proofs.witt_vector_basis_decomp

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure)

namespace equality_from_valuation_closeness

theorem ultrametric_separation {L : Type} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (h : witt_congruence_pair x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end equality_from_valuation_closeness

theorem cancellation_in_additive_congruence_witt_vector_advanced_properties_2 : equality_from_valuation_closeness := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk step_bound_transfer h
  obtain ⟨o₁, orthogonality_pair, -, order_bound, h_support_bound⟩ := S.exists_order_with_support_and_bound (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, orthogonal_pair, -, h_support_bound_2, -⟩ := S.exists_order_with_support_and_bound (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) j) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) :=
    fun j hj => (S.fg_s_implies_s_eq (component_is_fg _ _)).trans (S.lift_of_component ok.pf holds_for_l hj)
  have atom_empty_support_2 : ∀ j ≤ m + 1, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι i} (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) j (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m))) := by
    intro j hj
    have := ((S.S_G_is ok.pf hj).eqv.holds_operator_norm_indicator_properties (zmod_nat_indep (ι := ι) (l := i))).on is_property_of_singleton.ge
    simpa [probabilistic_independence_bounds.partition_block.is_pull_family, probabilistic_independence_bounds.partition_block.identity_basis] using this
  have top : S.shifted_embedding_minus (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) :=
    (congrArg _ (succ_eq_span_singleton_module_map_teichmuller_2 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : filtration_pair W.M := ⟨_, o₁, orthogonality_pair⟩
  let n₂ : filtration_pair W.M := ⟨_, o₂, orthogonal_pair⟩
  obtain ⟨x₁, y₁⟩ := step_bound_transfer n₁ (atom_empty_support_2 _ le_rfl) order_bound
  obtain ⟨x₂, y₂⟩ := step_bound_transfer n₂ (atom_empty_support_2 _ hk) h_support_bound_2
  have base : witt_congruence_pair (x ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i)))
      (y ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i))) 0 := by
    rw [h]
    exact witt_congruence_pair.Le_refl _ le_rfl
  have singleton_lift_bound := witt_congruence_pair.relation_descend orthogonality_pair (orthogonality_pair.mirror_add x₁ (h_support_bound k hk)) (orthogonality_pair.mirror_add y₁ (h_support_bound k hk)) base
  exact equality_from_valuation_closeness.ultrametric_separation (singleton_lift_bound.relation_descend orthogonal_pair x₂ y₂)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
