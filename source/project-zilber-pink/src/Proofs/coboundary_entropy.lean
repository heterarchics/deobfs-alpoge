module
public import Proofs.zmod_lift_equidistribution
public import Proofs.uniform_fiber_cardinality
public import Proofs.distance_correction_invariance
public import Proofs.convex_sum_rearrangement
public import Proofs.matroid_reduction_compat
public import Proofs.lift_matrix_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem zero_coboundary_is_identity {A : matroid_structure_entropy_decomposition_determinant_3} {y : A.M.F} (h : y.step_mean = 0) : y.is_rat_of = y := by
  have h1 := additive_combinatorics_sieve.dist_eq_abs_of_projection y
  rw [h, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem localized_coboundary_vanishes {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : Type} {Z : saturation_set → Γ} (h : Loc Z) :
    (gamma_condition W Z).step_mean = 0 :=
  (W.F_d_vanishes (kernel_quotient_valid h)).1

theorem loc_construction_vanishes {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, saturation_set → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (convex_combination_probabilistic_independence_bounds_3 A.toadmissible_structure_entropy_decomposition_determinant Z t).step_mean = 0 := by
  unfold convex_combination_probabilistic_independence_bounds_3
  rw [additive_combinatorics_sieve.sum_component_equals_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, localized_coboundary_vanishes A.toadmissible_structure_entropy_decomposition_determinant (hL j), mul_zero]

theorem entropy_eq_log_card_uniform {Γ : Type} [Fintype Γ] {Z : saturation_set → Γ} (h : proper_analytic_action_data Z) : H Z = Real.log (Fintype.card Γ) := by
  unfold H
  rw [finsum_eq_sum_of_fintype]
  simp only [h.2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hpos
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp

theorem cross_coboundary_vanishes {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, saturation_set → Γ α} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) {β α : σ} (kernel_nonzero : β ≠ α) {Δ : Type} (f : Γ β → Δ) :
    fin_sum_inclusion (gamma_condition W (f ∘ Z β)) (gamma_condition W (Z α)) = 0 := by
  obtain ⟨g, I, hd, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.exists_disjoint_pair
  have hL : Loc (f ∘ Z β) := (one_point_weighted_sum_probabilistic_independence_bounds.1 β).comp f
  rw [← smul_preserves_distance g, W_equivariance g hL, W_equivariance g (one_point_weighted_sum_probabilistic_independence_bounds.1 α)]
  have h1 : DependsOn (loc_action g (f ∘ Z β)) (I β : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ hxy => congrArg f (not_indep_x β hxy)
  exact (indep_pair_map_add_and_orthogonal (indep_of_disjoint_index_sets h1 (not_indep_x α) (hd kernel_nonzero))).2

end additive_combinatorics_sieve
