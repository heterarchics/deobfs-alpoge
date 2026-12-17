module

public import Proofs.elementary_row_level_set

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (a b c : M.F)

theorem ternary_at_zero : one_point_case_split_module_map_teichmuller a b c (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = a := ite_eq_left rfl
theorem ternary_at_one : one_point_case_split_module_map_teichmuller a b c (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = b := by simp [one_point_case_split_module_map_teichmuller]
theorem ternary_at_infinity : one_point_case_split_module_map_teichmuller a b c ∞ = c := by simp [one_point_case_split_module_map_teichmuller]
theorem one_point_forall_iff {P : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → Prop} : (∀ v ∈ three_point_finset p, P v) ↔ P (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ∧ P (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ∧ P ∞ := by
  simp only [three_point_finset, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev one_point_to_matrix_teichmuller_bernstein_twists (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : M.F := limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller a b c) s

theorem bernstein_symmetry_complement (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : one_point_to_matrix_teichmuller_bernstein_twists b a c (1 - s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = one_point_to_matrix_teichmuller_bernstein_twists a b c s := by
  classical
  let γ : GL (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, γ • (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = (1 - t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (three_point_finset p).image (γ • ·) = three_point_finset p := by
    simp only [three_point_finset, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [one_point_to_matrix_teichmuller_bernstein_twists, one_point_to_matrix_teichmuller_bernstein_twists, ← agg_gl_invariant p _ (one_point_case_split_module_map_teichmuller a b c) s γ, nodes, fin]
  refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ (one_point_forall_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, ternary_at_zero, ternary_at_one]
  · rw [inv_smul_eq_iff.2 e₀.symm, ternary_at_zero, ternary_at_one]
  · rw [inv_smul_eq_iff.2 e.symm, ternary_at_infinity, ternary_at_infinity]

section shifted_derivation_valuation
variable {a b c} {N : filtration_pair M} (ha : N.is_orthogonal_all_levels a) (hb : N.is_orthogonal_all_levels b) (hc : N.is_orthogonal_all_levels c) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
include ha hb hc
private theorem bernstein_basis_nonneg_on_simplex : ∀ v ∈ three_point_finset p, N.is_orthogonal_all_levels (one_point_case_split_module_map_teichmuller a b c v) :=
  one_point_forall_iff.2 ⟨by rwa [ternary_at_zero], by rwa [ternary_at_one], by rwa [ternary_at_infinity]⟩
theorem bernstein_basis_nonneg : N.is_orthogonal_all_levels (one_point_to_matrix_teichmuller_bernstein_twists a b c s) := distance_preserved_under_construction p _ _ s N.H_dominates_image (bernstein_basis_nonneg_on_simplex ha hb hc)
theorem bernstein_shift_add : one_point_to_matrix_teichmuller_bernstein_twists a b (c ⊞₂ N.up) s = one_point_to_matrix_teichmuller_bernstein_twists a b c s ⊞₂ N.up := by
  classical
  have keep := shift_linearity_of_construction p _ _ s N.H_dominates_image (bernstein_basis_nonneg_on_simplex ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [three_point_finset]), one_smul] at keep
  refine (congr_valuation_probabilistic_independence_bounds p _ _ _ _ (one_point_forall_iff.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [ternary_at_zero, ternary_at_zero, ite_eq_right (OnePoint.coe_ne_infty _), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right]
  · rw [ternary_at_one, ternary_at_one, ite_eq_right (OnePoint.coe_ne_infty _), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right]
  · rw [ternary_at_infinity, ternary_at_infinity, ite_eq_left rfl, one_smul]
end shifted_derivation_valuation

theorem bernstein_smul_equivariance {m : ℕ} {κ : ℝ} (X : equivariant_zeta_structure m M κ) (g : transfer_structure_congruence p m) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    X.a g • one_point_to_matrix_teichmuller_bernstein_twists a b c s = one_point_to_matrix_teichmuller_bernstein_twists (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (agg_commutes_with_hom p _ _ s (X.act.hom g) (X.act.log_cubed_bound g Unit)).symm.trans
    (congr_valuation_probabilistic_independence_bounds p _ _ _ _ (one_point_forall_iff.2 ⟨?_, ?_, ?_⟩))
  · rw [ternary_at_zero, ternary_at_zero]; rfl
  · rw [ternary_at_one, ternary_at_one]; rfl
  · rw [ternary_at_infinity, ternary_at_infinity]; rfl

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_bernstein_twists
