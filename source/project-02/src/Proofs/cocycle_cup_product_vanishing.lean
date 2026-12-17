module

public import Proofs.coefficient_vanishing_identities
import Proofs.spectral_sum_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {a₂ : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data shifted_map_pairing_identities

theorem one_point_cocycle_vanishes {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    dual_eval_map p 2 ((reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n)).1 (one_point_to_finsupp s)) = 0 := by
  have h₀ : (reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n)).1 (e p 0) = e p 0 := reindex_hom_fixes_outside_range nat_succ_embedding _ zero_not_in_range_shifted_map_pairing_identities_2
  have h₁ : (reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n)).1 (e p 1) = e p (n + 1) := by
    have := reindex_hom_intertwines_embed nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n) (e p 0)
    simpa using this
  have h₂ : dual_eval_map p 2 (e p (n + 1)) = 0 := by
    rw [dual_basis_eval_probabilistic_independence_bounds, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [one_point_to_finsupp, h₀, h₁, h₂]

theorem exists_basis_element_nonvanishing_on_cocycle_kernel {v : finsupp_zmod_p p} (frame_derivative_formula : v ≠ 0) (h : dual_eval_map p 2 v = 0) :
    ∃ j, dual_eval_map p 2 (e p j) = 0 ∧ finsupp_to_linear_map v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 frame_derivative_formula
  refine ⟨j, ?_, ?_⟩
  · rw [dual_basis_eval_probabilistic_independence_bounds, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [pairing_symm, pairing_basis_elem]

theorem cup_product_vanishing_on_kernel_pair (X : full_equivalence_data a) {A : M.Sub Unit}
    (hA : ∀ v ψ, dual_eval_map p 2 v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F v) (X.H ψ) A) {v : finsupp_zmod_p p}
    (frame_derivative_formula : v ≠ 0) (h : dual_eval_map p 2 v = 0) : inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A) (X.F v) = 0 ∧ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A) (X.H (finsupp_to_linear_map v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := zmodq_module_extension frame_derivative_formula
  obtain ⟨j, hj, h₂⟩ := exists_basis_element_nonvanishing_on_cocycle_kernel frame_derivative_formula h
  exact ⟨(X.character_vanishing_pairing (.inr (dual_basis_finite_support 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.character_vanishing_pairing (.inr (dual_basis_finite_support 2)) hA hj (nonzero_finsupp_maps_to_qualifying_linear_map frame_derivative_formula) h₂).2⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : full_equivalence_data a₂} (Φ : approximation_structure_probabilistic_independence_bounds X 0)
variable {i : group_compatible_matroid_morphism a a₂} (hΦ : Φ.good_function_structure_probabilistic_independence_bounds i) {z : M.F} (h₀ : inner_product_form (i.to_module_map z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, dual_eval_map p 2 v = 0 → inner_product_form (i.to_module_map z) (X.F v) = 0)
include hΦ h₀ hz
theorem cup_product_with_cyclotomic_element_nonneg {n : ℕ} (hn : n ≠ 1) : 0 ≤ inner_product_form (i.to_module_map z) (Φ.H (e p n)) := by
  set g := reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p 0 n) with hg
  have back : a₂.to_module_map g (i.to_module_map (a.to_module_map g⁻¹ z)) = i.to_module_map z := by
    rw [← i.iso_map_commutes_with_equiv, ← group_action_on_matroid.action_map_mul, mul_inv_cancel, group_action_on_matroid.action_map_one]
  have move : ∀ x, inner_product_form x (i.to_module_map (a.to_module_map g⁻¹ z)) = inner_product_form (i.to_module_map z) (a₂.to_module_map g x) := fun x => by
    rw [← action_preserves_distance_shifted_map_pairing_identities a₂ g, back, dist_symm_normed_cone_structure]
  have h := hΦ.1 (a.to_module_map g⁻¹ z) (((f_h_dependent X 0).step_decomposition_iff _).2 ?_)
  · rw [move, Φ.module_map_eq _ _ (basis_ne_zero_x 0), swap_map_eval_on_embedding, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.module_map_equiv _ _ (one_point_map_nonzero_probabilistic_independence_bounds s)]
      exact hz _ (by simpa using one_point_map_nonzero_probabilistic_independence_bounds s) (one_point_cocycle_vanishes hn s)
  · rw [dist_symm_normed_cone_structure, move, dist_symm_normed_cone_structure _ (X.h 0), move, action_f_zero_is_fixed, action_h_zero_is_fixed, h₀, hz _ (basis_ne_zero_x 0) (by simp), add_zero]
theorem cup_product_with_phi_nonneg : 0 ≤ inner_product_form (i.to_module_map z) Φ.interleaved_element_construction := by
  have hb : 0 ≤ inner_product_form Φ.b (i.to_module_map z) := Φ.depends_on_union_smul.limit_preserves_ball_bound <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (cup_product_with_cyclotomic_element_nonneg Φ hΦ h₀ hz hn).trans_eq (dist_symm_normed_cone_structure _ _)
  refine le_trans ?_ (inner_add_le_right _ _ _)
  rwa [bregman_smul_right, h₀, mul_zero, add_zero, dist_symm_normed_cone_structure]

end entropy_decomposition_determinant.probabilistic_independence_bounds.extension_compatibility
