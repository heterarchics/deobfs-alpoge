import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

namespace ball_measurable

variable {p : ℕ} [Fact p.Prime] [NeZero p] {witness_structure_algebraic_independence_closure : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ}

theorem ball_is_measurable (S : dense_embedding_data witness_structure_algebraic_independence_closure n lam η) (r : witness_structure_algebraic_independence_closure.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.map_2 y) ≤ e) : closed_convex_nonempty {v : S.W.M.F | dist r (S.map_2 v) ≤ e} := by
  have iso : Isometry S.map_2 := finite_strict_complete_distance.isometry_is_isometry S.φ S.r_log_bound
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [isometry_preserves_geodesic_convex_geometry_busemann iso a b ht]
  have cn := convex_combination_distance_bound_convex_geometry_busemann_2 (S.map_2 a) (S.map_2 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (holds_commutation_under_algebra_map (S.map_2 a) (S.map_2 b) t) ^ 2 ≤ e ^ 2 := by
    have multi_index_sub_add_single := pow_le_pow_left₀ dist_nonneg ha 2
    have pointwise_subset_of_family_eq := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.map_2 a) (S.map_2 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end ball_measurable

theorem metric_space_measurable_balls : ball_measurable := by
  intro p _ _ witness_structure_algebraic_independence_closure n lam η e Γ Δ S Z T y r morphism_evaluation_at_points hT hy h
  obtain ⟨I, hI⟩ := morphism_evaluation_at_points
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hT
  have one : dist r (S.map_2 y) ≤ e := by simpa using h 1 rfl
  exact renaming_stabilizer_and_projections.depends_on_membership_transfer (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.atom_in_empty_support left_kernel_of_one_minus_eps).mono Finset.subset_union_right)
    (ball_measurable.ball_is_measurable S r one) fun g _ hg _ _ => h g hg

end bounded_height_framework_2.E.lattice_approximation_construction
