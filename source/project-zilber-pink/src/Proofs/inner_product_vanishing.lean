module

public import Proofs.normed_cone_level_properties
import Proofs.isometry_action_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
  {a₂ : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data shifted_map_pairing_identities

theorem zmod_vanishing {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    dual_eval_map p 2 ((reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n)).1 (one_point_to_finsupp s)) = 0 := by
  have h₁ : (reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n)).1 (e p 1) = e p (n + 1) := by
    simpa using reindex_hom_intertwines_embed nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n) (e p 0)
  induction s using OnePoint.rec <;>
    simp [one_point_to_finsupp, h₁, restriction_fixes_outside nat_succ_embedding _ zero_not_in_range_shifted_map_pairing_identities_3, show (2 : ℕ) ≠ n + 1 by omega]

theorem exists_basis_element_nonzero_coeff {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) (h : dual_eval_map p 2 v = 0) :
    ∃ j, dual_eval_map p 2 (e p j) = 0 ∧ finsupp_to_character v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 boolean_component_weight
  refine ⟨j, ?_, by rwa [finsupp_to_character_symmetric, finsupp_to_character_of_basis]⟩
  rw [basis_eval_at_index_probabilistic_independence_bounds, ite_eq_right_iff]
  rintro rfl
  exact absurd h hj

theorem vanishing_pair_from_annihilator (X : full_equivalence_data a) {A : M.Sub Unit}
    (hA : ∀ v ψ, dual_eval_map p 2 v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F v) (X.H ψ) A)
    {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) (h : dual_eval_map p 2 v = 0) :
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv A) (X.F v) = 0 ∧ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv A) (X.H (finsupp_to_character v)) = 0 := by
  obtain ⟨j, hj2, hj⟩ := exists_basis_element_nonzero_coeff boolean_component_weight h
  have index_bound : dual_eval_map p j v ≠ 0 := by rwa [finsupp_to_character_symmetric, finsupp_to_character_of_basis] at hj
  exact ⟨(X.sub_orthogonality_from_frame_data (.inr (basis_vector_is_finite_support 2)) hA h (basis_vector_is_finite_support j) index_bound).1,
    (X.sub_orthogonality_from_frame_data (.inr (basis_vector_is_finite_support 2)) hA hj2 (nonzero_finsupp_gives_nontrivial_character boolean_component_weight) hj).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : full_equivalence_data a₂}
  (Φ : approximation_structure_probabilistic_independence_bounds X 0)
variable {i : equivariant_morphism_structure a a₂} (hΦ : Φ.good_function_structure_probabilistic_independence_bounds i) {z : M.F} (h₀ : fin_sum_inclusion (i.to_module_map z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, dual_eval_map p 2 v = 0 → fin_sum_inclusion (i.to_module_map z) (X.F v) = 0)
include hΦ h₀ hz
theorem nonneg_eval_at_basis_element {n : ℕ} (hn : n ≠ 1) : 0 ≤ fin_sum_inclusion (i.to_module_map z) (Φ.H (e p n)) := by
  set g := reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n)
  have back : a₂.to_module_map g (i.to_module_map (a.to_module_map g⁻¹ z)) = i.to_module_map z := by
    rw [i.morphism_equivariance, ← group_action_on_matroid.group_action_mul_group_action_on_filtration, mul_inv_cancel, group_action_on_matroid.group_action_identity_group_action_on_filtration]
  have h_inner_product_invariant : ∀ v ≠ 0, fin_sum_inclusion (i.to_module_map (a.to_module_map g⁻¹ z)) (X.F v) = fin_sum_inclusion (i.to_module_map z) (X.F (g.1 v)) :=
    fun v boolean_component_weight => by rw [← back, ← X.module_map_equiv _ _ boolean_component_weight, action_preserves_distance_shifted_map_pairing_identities]
  have hf := h_inner_product_invariant _ (basis_ne_zero_x 0)
  rw [restriction_fixes_outside nat_succ_embedding _ zero_not_in_range_shifted_map_pairing_identities_3, hz _ (basis_ne_zero_x 0) (by simp)] at hf
  have hh : fin_sum_inclusion (i.to_module_map (a.to_module_map g⁻¹ z)) (X.h 0) = 0 := by rw [← action_preserves_distance_shifted_map_pairing_identities a₂ g, back, action_h_zero_is_fixed, h₀]
  have pos := hΦ.1 _ ((dual_pair_predicate_holds X 0).zeta_triple_ordering_one (by rw [hf, hh, add_zero]))
  rw [Finset.sum_eq_zero fun s _ => by
    rw [hermitian_trace_form_symmetric, h_inner_product_invariant _ (one_point_embedding_nonzero s)]
    exact hz _ ((LinearEquiv.map_ne_zero_iff _).2 (one_point_embedding_nonzero s)) (zmod_vanishing hn s)] at pos
  rw [← Equiv.swap_apply_left 0 n, ← swap_action_on_basis, ← Φ.module_map_eq _ _ (basis_ne_zero_x 0), ← back, action_preserves_distance_shifted_map_pairing_identities, hermitian_trace_form_symmetric]
  simpa using pos
theorem nonneg_eval_at_phi : 0 ≤ fin_sum_inclusion (i.to_module_map z) Φ.reindex_family_via_equiv_structure_transfer_via_reindexing := by
  have hb : 0 ≤ fin_sum_inclusion Φ.b (i.to_module_map z) := Φ.H_property.limit_lower_bound_eventually ((eventually_gt_atTop 1).mono fun n hn =>
    hermitian_trace_form_symmetric (i.to_module_map z) _ ▸ nonneg_eval_at_basis_element Φ hΦ h₀ hz hn.ne')
  have := additive_pairing (i.to_module_map z) Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [inner_smul_right_normed_cone_structure, h₀, mul_zero, hermitian_trace_form_symmetric (i.to_module_map z)] at this
  rw [approximation_structure_probabilistic_independence_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
