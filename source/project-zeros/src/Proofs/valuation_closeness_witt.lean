module

public import Proofs.witt_vector_shift
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.zmod_gauss_sum_decomposition_2
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.finitely_generated_submodule
public import Proofs.step_function_symmetry

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure)

namespace equality_from_valuation_closeness

theorem ultrametric_separation {L : Type} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} (h : corner_distance_structure x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end equality_from_valuation_closeness

theorem cancellation_in_additive_congruence_witt_vector_advanced_properties_2 : equality_from_valuation_closeness := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk transitive_via h
  obtain ⟨o₁, orthogonality_pair, -, order_bound, h_support_bound_2⟩ := S.exists_ordering_with_property (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, orthogonal_pair_3, -, h_support_bound_4, -⟩ := S.exists_ordering_with_property (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.modular_filter_def (combined_subspace U) lam ι (span_scaled_element (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m) j) = S.G (combined_subspace U) (m + 1) j (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) :=
    fun j hj => (S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _)).trans (S.constructed_object_at_coordinate_equals_G ok.pf elements_satisfy_condition hj)
  have atom_empty_support_2 : ∀ j ≤ m + 1, probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 {combined_selection p m ι i} (S.G (combined_subspace U) (m + 1) j (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m))) := by
    intro j hj
    have := ((S.G_satisfies_property ok.pf hj).eqv.span_implies (v_d_is_independent_set (ι := ι) (l := i))).on span_is_element.ge
    simpa [probabilistic_independence_bounds.partition_block.is_pull_family, probabilistic_independence_bounds.partition_block.identity_basis] using this
  have top : S.modular_filter_def (combined_subspace U) lam ι (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) = S.G (combined_subspace U) (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) :=
    (congrArg _ (span_scaled_succ_eq_span _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : filtration_pair W.M := ⟨_, o₁, orthogonality_pair⟩
  let n₂ : filtration_pair W.M := ⟨_, o₂, orthogonal_pair_3⟩
  obtain ⟨x₁, y₁⟩ := transitive_via n₁ (atom_empty_support_2 _ le_rfl) order_bound
  obtain ⟨x₂, y₂⟩ := transitive_via n₂ (atom_empty_support_2 _ hk) h_support_bound_4
  have base : corner_distance_structure (x ⊞₂ S.G (combined_subspace U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) ⊞₂ S.G (combined_subspace U) (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i)))
      (y ⊞₂ S.G (combined_subspace U) (m + 1) k (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i : finsupp_zmod_p_pow p m)) ⊞₂ S.G (combined_subspace U) (m + 1) (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds i))) 0 := by
    rw [h]
    exact corner_distance_structure.norm_self_le _ le_rfl
  have singleton_lift_bound := corner_distance_structure.of_stab orthogonality_pair (orthogonality_pair.between_add_closed x₁ (h_support_bound_2 k hk)) (orthogonality_pair.between_add_closed y₁ (h_support_bound_2 k hk)) base
  exact equality_from_valuation_closeness.ultrametric_separation (singleton_lift_bound.of_stab orthogonal_pair_3 x₂ y₂)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
