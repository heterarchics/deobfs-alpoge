import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace equivariant_lift_commutes

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem equivalence_of_lifted_sum {y : reduction_structure_residue_map_module_structure W (j + 1)} {y' : reduction_structure_residue_map_module_structure W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E₂)) (v : Fin 3) :
    stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E E₂) (y (linear_form_shift E E₂ ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  cond_set_closed_add ((hy.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE _)).1).mono (shift_preserves_condition_weighted_triple_approximation (independent_family_measure.relation_left_projection _ _) (independent_family_measure.relation_right_projection _ _) _))
    (((hy'.comp (lift_map_is_injective (Nat.le_succ j))).holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1).mono
      (independent_family_measure.relation_right_projection _ _))

theorem equivariant_scalar_action_commutes (hp : 7 ≤ p) (θ : ℝ≥0) {y : reduction_structure_residue_map_module_structure W (j + 1)} {y' : reduction_structure_residue_map_module_structure W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E₂)) (g : equiv_relabeling_as_monodromy_matrix) :
    g • theta_weighted_combination θ y y' E E₂ = theta_weighted_combination θ y y' (loc_rename g E) (loc_rename g E₂) := by
  unfold theta_weighted_combination
  rw [weighted_triple_equivariance hp hE.1 (equivalence_of_lifted_sum hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_add_2, hy g _ (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE _)).1, shift_commutes_with_action,
    (hy'.comp (lift_map_is_injective (Nat.le_succ j))) g _ (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1]

end equivariant_lift_commutes

open equivariant_lift_commutes in
theorem trivial_prop_wrapper_equivalence : equivariant_lift_commutes := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := integer_module_rank_bound (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : product_finite_type => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A₁ A₂) := hA
  have u₁ := (indep_pair_iff_probabilistic_independence_bounds_2.1 hA).1
  obtain ⟨eqv, -⟩ := equiv_and_proj_fixed_point u₁ (projection_is_fixed_point A₁ (theta_weighted_combination θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : loc_rename g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : loc_rename g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, satisfies_eval_eq_smul (projection_is_fixed_point _ _), barycenter_equivariance_probabilistic_independence_bounds_2, equivariant_scalar_action_commutes hp θ hy hy' hA, g₂]

end bounded_height_framework_2.E.lattice_approximation_construction
