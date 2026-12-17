module

public import Proofs.level_set_submodule

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (a b c : M.F)

theorem interpolation_at_zero_is_a : one_point_case_split_module_map_teichmuller a b c (0 : positive_valuation_set p) = a := by
  simp [one_point_case_split_module_map_teichmuller]
theorem interpolation_at_one_is_b : one_point_case_split_module_map_teichmuller a b c (1 : positive_valuation_set p) = b := by
  simp [one_point_case_split_module_map_teichmuller]
theorem interpolation_at_infinity_is_c : one_point_case_split_module_map_teichmuller a b c ∞ = c := by
  simp [one_point_case_split_module_map_teichmuller]
theorem onepoint_forall_iff {P : OnePoint (positive_valuation_set p) → Prop} : (∀ v ∈ three_point_finset p, P v) ↔
    P (0 : positive_valuation_set p) ∧ P (1 : positive_valuation_set p) ∧ P ∞ := by
  simp [three_point_finset]

abbrev dimension_decomposition_step (s : OnePoint (positive_valuation_set p)) : M.F := limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b c) s

theorem moeb_symmetry (s : positive_valuation_set p) : dimension_decomposition_step b a c (1 - s : positive_valuation_set p) = dimension_decomposition_step a b c s := by
  classical
  let γ : GL (Fin 2) (positive_valuation_set p) := .mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have hγ : ∀ t : positive_valuation_set p, γ • (t : OnePoint (positive_valuation_set p)) = ((1 - t : positive_valuation_set p) : OnePoint (positive_valuation_set p)) :=
      fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    ring_nf
  have hi : γ • (∞ : OnePoint (positive_valuation_set p)) = ∞ := by
    simp [γ, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hN : (three_point_finset p).image (γ • ·) = three_point_finset p := by
    simp [three_point_finset, hγ, hi, Finset.image_insert, Finset.insert_comm]
  unfold dimension_decomposition_step
  rw [← sum_gl_invariant p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b c) s γ, hN, hγ]
  refine sum_congr_probabilistic_independence_bounds _ _ _ _ _ (onepoint_forall_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_self]), interpolation_at_zero_is_a, interpolation_at_one_is_b]
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_zero]), interpolation_at_zero_is_a, interpolation_at_one_is_b]
  · rw [inv_smul_eq_iff.2 hi.symm, interpolation_at_infinity_is_c, interpolation_at_infinity_is_c]

section shifted_derivation_valuation
variable {a b c} {N : filtration_pair M} (ha : N.good_matrix_predicate a) (hb : N.good_matrix_predicate b) (hc : N.good_matrix_predicate c)
  (s : OnePoint (positive_valuation_set p))
include ha hb hc
private theorem moeb_maps_into_neighborhood : ∀ v ∈ three_point_finset p, N.good_matrix_predicate (one_point_case_split_module_map_teichmuller a b c v) := by
  exact onepoint_forall_iff.2 ⟨by rwa [interpolation_at_zero_is_a], by rwa [interpolation_at_one_is_b], by rwa [interpolation_at_infinity_is_c]⟩
theorem moeb_value_in_neighborhood : N.good_matrix_predicate (dimension_decomposition_step a b c s) := by
  exact closeness_preserved_under_frobenius_sum p _ _ s N.weight_inverse_exists (moeb_maps_into_neighborhood ha hb hc)
theorem moeb_commutes_with_add : dimension_decomposition_step a b (c ⊞₂ N.up) s = dimension_decomposition_step a b c s ⊞₂ N.up := by
  classical
  have key := sum_add_smul_eq p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b c) s N.weight_inverse_exists (moeb_maps_into_neighborhood ha hb hc)
    fun v => if v = ∞ then 1 else 0
  rw [show ∑ v ∈ three_point_finset p, (if v = ∞ then 1 else 0 : ℝ≥0) = 1 by simp [three_point_finset], one_smul] at key
  rw [← key]
  exact sum_congr_probabilistic_independence_bounds _ _ _ _ _ (onepoint_forall_iff.2 ⟨by simp [interpolation_at_zero_is_a, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3],
    by simp [interpolation_at_one_is_b, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3], by simp [interpolation_at_infinity_is_c]⟩)
end shifted_derivation_valuation

theorem moeb_smul_compat {m : ℕ} {κ : ℝ} (X : equivariant_zeta_structure m M κ) (g : transfer_structure_congruence p m) (s : OnePoint (positive_valuation_set p)) :
    X.a g • dimension_decomposition_step a b c s = dimension_decomposition_step (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (commorphism_preserves_weighted_sum p _ _ s (X.act.hom g) (X.act.theta_log_map g Unit)).symm.trans
    (sum_congr_probabilistic_independence_bounds _ _ _ _ _ fun v _ => ?_)
  unfold one_point_case_split_module_map_teichmuller
  split_ifs <;> rfl

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
