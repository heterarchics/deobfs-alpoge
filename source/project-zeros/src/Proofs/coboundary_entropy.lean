module
public import Proofs.zmod_lift_independence
public import Proofs.fiber_cardinality_sieve
public import Proofs.distance_correction_invariance
public import Proofs.convex_sum_pairing_bounds
public import Proofs.matroid_reduction_compatibility
public import Proofs.lift_construction_height_bound

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem zero_coboundary_is_identity {A : matroid_structure_entropy_decomposition_determinant_3} {y : A.M.F} (h : y.step_mean = 0) : y.is_rat_of = y := by
  have h1 := additive_combinatorics_sieve.dist_eq_abs_of_projection y
  rw [h, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem localized_coboundary_vanishes {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) :
    (kernel_quotient_path_construction W Z).step_mean = 0 :=
  (W.F_d_vanishes (kernel_quotient_valid h)).1

theorem loc_construction_vanishes {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, product_finite_type → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (matrix_patch A.toadmissible_structure_entropy_decomposition_determinant Z t).step_mean = 0 := by
  unfold matrix_patch
  rw [additive_combinatorics_sieve.sum_zero_mean]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, localized_coboundary_vanishes A.toadmissible_structure_entropy_decomposition_determinant (hL j), mul_zero]

theorem entropy_eq_log_card_uniform {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (h : uniform_random_variable Z) : H Z = Real.log (Fintype.card Γ) := by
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
    {Z : ∀ α, product_finite_type → Γ α} (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) {β α : σ} (kernel_nonzero_2 : β ≠ α) {Δ : Type} (f : Γ β → Δ) :
    inner_product_form (kernel_quotient_path_construction W (f ∘ Z β)) (kernel_quotient_path_construction W (Z α)) = 0 := by
  obtain ⟨g, I, hd, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.cardinality_injection_bound
  have hL : Loc (f ∘ Z β) := (one_point_weighted_sum_probabilistic_independence_bounds.1 β).comp f
  rw [← smul_preserves_distance g, W_equivariance g hL, W_equivariance g (one_point_weighted_sum_probabilistic_independence_bounds.1 α)]
  have h1 : DependsOn (loc_action g (f ∘ Z β)) (I β : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ hxy => congrArg f (not_indep_x β hxy)
  exact (indep_pair_map_add_and_orthogonal (indep_of_disjoint_index_sets h1 (not_indep_x α) (hd kernel_nonzero_2))).2

end additive_combinatorics_sieve
