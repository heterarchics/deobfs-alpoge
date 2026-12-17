module

public import Proofs.fixed_points_convexity

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant
open katet_metric_space
namespace partition_degree_bounds

structure weak_midpoint_inequality {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure approximate_minimizer {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  submodule_map_sum_elim_zero : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ ker_cod_restrict : F → ℝ} {y y' : F}

theorem weak_midpoint_inequality.weak_midpoint_implies_approximate_minimizer_exists (h : weak_midpoint_inequality 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, approximate_minimizer 𝓕 π Λ ε Ψ y := by
  have top : ∀ z ∈ 𝓕, Ψ z ≤ sSup (Ψ '' 𝓕) := fun z hz => le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, lambda_at_least_100⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  refine ⟨y, hy, fun z hz => by linarith [top z hz], fun z hz => ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

theorem approximate_minimizer.approximate_minimizer_near_optimal_close (h : approximate_minimizer 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕)
    (e : Ψ z = Ψ y) : dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sq : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by
    rw [le_div_iff₀ hΛ]
    nlinarith [h.submodule_map_sum_elim_zero z hz]
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]

theorem approximate_minimizer.limit_is_lipschitz (h : approximate_minimizer 𝓕 π Λ ε Ψ y) (h' : approximate_minimizer 𝓕 π Λ ε ker_cod_restrict y') (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (minimizer_stability : (Ψ y - ker_cod_restrict y) - (Ψ y' - ker_cod_restrict y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s1 := h.submodule_map_sum_elim_zero y' h'.mem
  have s2 := h'.submodule_map_sum_elim_zero y h.mem
  rw [dist_comm (π y')] at s2
  have hr := Real.sq_sqrt (div_nonneg hε hΛ.le)
  have poly_f := Real.sqrt_nonneg (ε / Λ)
  generalize dist (π y) (π y') = d at *
  generalize √(ε / Λ) = r at *
  have key : Λ * d ^ 2 ≤ 2 * a * d + 16 * (Λ * r ^ 2) := by
    rw [hr, mul_div_cancel₀ _ hΛ.ne']
    linarith
  have main : d * Λ ≤ 2 * a + 4 * r * Λ := by
    by_contra! hlt
    have linear_combination_bounded_by_exponential : 4 * r ≤ d := by nlinarith
    have d0 : 0 < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hlt d0,
      mul_le_mul_of_nonneg_left linear_combination_bounded_by_exponential (by positivity : 0 ≤ 4 * r * Λ)]
  rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
  linarith

end Metric

variable {X : Type} [MetricSpace X] [katet_metric_space X] [MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X]
  [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X]
  (fix : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty)
include fix

theorem projection_mem_set (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (p : X) : proj (fixed_points_set_entropy_decomposition_determinant_3 X Z) p ∈ fixed_points_set_entropy_decomposition_determinant_3 X Z :=
  proj_mem (is_convex fix Z) p

theorem projection_triangle_inequality_energy_approximation_bounds (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (p q : X) :
    dist p (proj (fixed_points_set_entropy_decomposition_determinant_3 X Z) p) ≤ dist p q + dist q (proj (fixed_points_set_entropy_decomposition_determinant_3 X Z) q) :=
  (proj_minimizes_distance_convex_geometry_busemann (is_convex fix Z) p (projection_mem_set fix Z q)).trans (dist_triangle _ _ _)

theorem proj_inf_sq_dist_le_sum_sq {β : Type} (J : β → Finset pair_index_type_entropy_decomposition_determinant) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (fixed_points_set_entropy_decomposition_determinant_3 X (rescaled_eta (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (fixed_points_set_entropy_decomposition_determinant_3 X (rescaled_eta (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons, Finset.inf_eq_inter]
    exact (proj_intersection_pythagorean_bound fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem pairwise_disjoint_inf_biUnion_empty {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset pair_index_type_entropy_decomposition_determinant}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j, j ≠ i ∧ n ∈ I j := fun i => by
    simpa using Finset.mem_of_subset (Finset.inf'_le _ (Finset.mem_univ i)) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, hkj, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI hkj) hk hj

theorem fixed_point_approximation_bound {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {I : β → Finset pair_index_type_entropy_decomposition_determinant} (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X}
    (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (h_pi_commutes_smul : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (extended_config_implies_main : ∀ s, weak_midpoint_inequality 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ stab_u_alpha (rescaled_eta (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (minimizer_stability : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  obtain ⟨y, hy⟩ := (extended_config_implies_main .univ).weak_midpoint_implies_approximate_minimizer_exists ne hε
  have Z_satisfies_relation : ∀ i, dist (π y) (proj (fixed_points_set_entropy_decomposition_determinant_3 X (rescaled_eta ((Finset.univ.erase i).biUnion I))) (π y)) ≤
      2 * a / Λ + 8 * √(ε / Λ) := fun i => by
    obtain ⟨y', hy'⟩ := (extended_config_implies_main (Finset.univ.erase i)).weak_midpoint_implies_approximate_minimizer_exists ne hε
    have orbit := proj_displacement_bound fix (rescaled_eta ((Finset.univ.erase i).biUnion I)) (π y')
      (4 * √(ε / Λ)) fun g hg => by
        rw [← h_pi_commutes_smul, dist_comm]
        exact hy'.approximate_minimizer_near_optimal_close hΛ (smul_mem g y' hy'.mem) (inv _ g hg y' hy'.mem)
    linarith [projection_triangle_inequality_energy_approximation_bounds fix (rescaled_eta ((Finset.univ.erase i).biUnion I)) (π y) (π y'),
      hy.limit_is_lipschitz hy' hΛ hε.le ha (minimizer_stability i y hy.mem y' hy'.mem)]
  refine ⟨y, hy.mem, hy.le, proj (fixed_points_set_entropy_decomposition_determinant_3 X (rescaled_eta ∅)) (π y), ?_, ?_⟩
  · rw [← empty_finset_eq_fixed_points]
    exact projection_mem_set fix _ _
  have e_image_finset := proj_inf_sq_dist_le_sum_sq fix (fun i => (Finset.univ.erase i).biUnion I) (π y) Finset.univ_nonempty
  rw [pairwise_disjoint_inf_biUnion_empty hI] at e_image_finset
  refine e_image_finset.trans ((Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (Z_satisfies_relation i) 2).trans ?_)
  simp

end partition_degree_bounds
end entropy_decomposition_determinant
