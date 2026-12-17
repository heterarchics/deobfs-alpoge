import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

namespace ball_measurable

variable {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ}

theorem ball_is_measurable (S : dense_embedding_data analytic_continuation_data n lam η) (r : analytic_continuation_data.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.core_morphism_map y) ≤ e) : closed_convex_nonempty {v : S.W.M.F | dist r (S.core_morphism_map v) ≤ e} := by
  have iso : Isometry S.core_morphism_map := finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation S.φ S.theta_log_map
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [geodesic_commutes_with_isometry iso a b ht]
  have cn := convex_combination_distance_bound_convex_geometry_busemann_2 (S.core_morphism_map a) (S.core_morphism_map b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (to_transfer_data (S.core_morphism_map a) (S.core_morphism_map b) t) ^ 2 ≤ e ^ 2 := by
    have property_B_monotone_in_R := pow_le_pow_left₀ dist_nonneg ha 2
    have block_extract_lower_right := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.core_morphism_map a) (S.core_morphism_map b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end ball_measurable

theorem metric_space_measurable_balls : ball_measurable := by
  intro p _ _ analytic_continuation_data n lam η e Γ Δ S Z T y r one_point_weighted_sum_probabilistic_independence_bounds hT hy h
  obtain ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hT
  have one : dist r (S.core_morphism_map y) ≤ e := by simpa using h 1 rfl
  exact renaming_stabilizer_and_projections.canonical_representative_in_set (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.indep_implies_determined left_kernel_of_one_minus_eps).mono Finset.subset_union_right)
    (ball_measurable.ball_is_measurable S r one) fun g _ hg _ _ => h g hg

end bounded_height_framework.E.lattice_approximation_construction
