module

public import Proofs.level_set_submodule

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (a b c : M.F)

theorem moeb_at_zero : three_branch_moment_function a b c (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = a := by
  simp [three_branch_moment_function]
theorem moeb_at_one : three_branch_moment_function a b c (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = b := by
  simp [three_branch_moment_function]
theorem moeb_at_infinity : three_branch_moment_function a b c ∞ = c := by
  simp [three_branch_moment_function]
theorem onepoint_forall_iff {P : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → Prop} : (∀ v ∈ three_point_finset p, P v) ↔
    P (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ∧ P (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ∧ P ∞ := by
  simp [three_point_finset]

abbrev one_point_to_matrix_teichmuller_bernstein_twists (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : M.F := limit_of_frobenius_twists p (three_point_finset p) (three_branch_moment_function a b c) s

theorem moeb_symmetry (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : one_point_to_matrix_teichmuller_bernstein_twists b a c (1 - s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = one_point_to_matrix_teichmuller_bernstein_twists a b c s := by
  classical
  let γ : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := .mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have hγ : ∀ t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p, γ • (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = ((1 - t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :=
      fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    ring_nf
  have hi : γ • (∞ : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) = ∞ := by
    simp [γ, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hN : (three_point_finset p).image (γ • ·) = three_point_finset p := by
    simp [three_point_finset, hγ, hi, Finset.image_insert, Finset.insert_comm]
  unfold one_point_to_matrix_teichmuller_bernstein_twists
  rw [← sum_gl_invariant p (three_point_finset p) (three_branch_moment_function a b c) s γ, hN, hγ]
  refine sum_congr_probabilistic_independence_bounds _ _ _ _ _ (onepoint_forall_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_self]), moeb_at_zero, moeb_at_one]
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_zero]), moeb_at_zero, moeb_at_one]
  · rw [inv_smul_eq_iff.2 hi.symm, moeb_at_infinity, moeb_at_infinity]

section constrained_pair_type
variable {a b c} {N : filtration_pair M} (ha : N.good_matrix_predicate a) (hb : N.good_matrix_predicate b) (hc : N.good_matrix_predicate c)
  (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
include ha hb hc
private theorem moeb_maps_into_neighborhood : ∀ v ∈ three_point_finset p, N.good_matrix_predicate (three_branch_moment_function a b c v) := by
  exact onepoint_forall_iff.2 ⟨by rwa [moeb_at_zero], by rwa [moeb_at_one], by rwa [moeb_at_infinity]⟩
theorem moeb_value_in_neighborhood : N.good_matrix_predicate (one_point_to_matrix_teichmuller_bernstein_twists a b c s) := by
  exact closeness_preserved_under_frobenius_sum p _ _ s N.top_relation (moeb_maps_into_neighborhood ha hb hc)
theorem moeb_commutes_with_add : one_point_to_matrix_teichmuller_bernstein_twists a b (c ⊞₂ N.up) s = one_point_to_matrix_teichmuller_bernstein_twists a b c s ⊞₂ N.up := by
  classical
  have key := sum_add_smul_eq p (three_point_finset p) (three_branch_moment_function a b c) s N.top_relation (moeb_maps_into_neighborhood ha hb hc)
    fun v => if v = ∞ then 1 else 0
  rw [show ∑ v ∈ three_point_finset p, (if v = ∞ then 1 else 0 : ℝ≥0) = 1 by simp [three_point_finset], one_smul] at key
  rw [← key]
  exact sum_congr_probabilistic_independence_bounds _ _ _ _ _ (onepoint_forall_iff.2 ⟨by simp [moeb_at_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3],
    by simp [moeb_at_one, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3], by simp [moeb_at_infinity]⟩)
end constrained_pair_type

theorem moeb_smul_compat {m : ℕ} {κ : ℝ} (X : equivariant_zeta_structure m M κ) (g : transfer_structure_congruence p m) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    X.a g • one_point_to_matrix_teichmuller_bernstein_twists a b c s = one_point_to_matrix_teichmuller_bernstein_twists (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (commorphism_preserves_weighted_sum p _ _ s (X.act.hom g) (X.act.is_pow_of_succ g Unit)).symm.trans
    (sum_congr_probabilistic_independence_bounds _ _ _ _ _ fun v _ => ?_)
  unfold three_branch_moment_function
  split_ifs <;> rfl

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
