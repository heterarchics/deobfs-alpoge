import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace equivariant_lift_commutes

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem equivalence_of_lifted_sum {y : divisibility_structure W (j + 1)} {y' : divisibility_structure W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E E₂)) (v : Fin 3) :
    stabilizer_of_coloring (pair_height_add E E₂) (y (height_inv_real_le_two E E₂ ((degree_triple v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  predicate_closed_under_addition_sieve_projection_bounds ((hy.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE _)).1).mono (scaled_difference_preserves_property (independent_family_measure.array_satisfies_property_with_shift _ _) (independent_family_measure.Z_satisfies_property_with_shift _ _) _))
    (((hy'.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j))).span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1).mono
      (independent_family_measure.Z_satisfies_property_with_shift _ _))

theorem equivariant_scalar_action_commutes (hp : 7 ≤ p) (θ : ℝ≥0) {y : divisibility_structure W (j + 1)} {y' : divisibility_structure W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E E₂)) (g : equiv_relabeling_as_monodromy_matrix) :
    g • theta_weighted_combination θ y y' E E₂ = theta_weighted_combination θ y y' (loc_action g E) (loc_action g E₂) := by
  unfold theta_weighted_combination
  rw [scaled_family_group_equivariance hp hE.1 (equivalence_of_lifted_sum hy hy' hE) θ g]
  congr 1
  funext v
  rw [smul_add_distributive, hy g _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE _)).1, shift_commutes_with_group_action,
    (hy'.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j))) g _ (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1]

end equivariant_lift_commutes

open equivariant_lift_commutes in
theorem trivial_prop_wrapper_equivalence : equivariant_lift_commutes := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := integer_module_rank_bound (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : saturation_set => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : saturation_set → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : saturation_set → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : proper_analytic_action_data (pair_height_add A₁ A₂) := hA
  have u₁ := (indep_pair_iff_probabilistic_independence_bounds_3.1 hA).1
  obtain ⟨eqv, -⟩ := section_action_is_equiv_and_identity u₁ (holds_for_shifted A₁ (theta_weighted_combination θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : loc_action g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : loc_action g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, section_action_gives_group_action (holds_for_shifted _ _), barycenter_equivariance_probabilistic_independence_bounds_3, equivariant_scalar_action_commutes hp θ hy hy' hA, g₂]

end bounded_height_framework.E.lattice_approximation_construction
