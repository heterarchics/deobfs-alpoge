module

public import Proofs.fixed_points_projection

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant
open katet_metric_space
namespace partition_degree_bounds

structure midpoint_convexity_condition {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) : Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure near_optimal_point {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  invariant_2 : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ ker_cod_restrict : F → ℝ} {y y' : F}

theorem midpoint_convexity_condition.midpoint_implies_near_optimal_exists (h : midpoint_convexity_condition 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, near_optimal_point 𝓕 π Λ ε Ψ y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, of_target⟩ := exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  have le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε := fun z hz => by linarith [le_csSup h.bdd ⟨z, hz, rfl⟩]
  refine ⟨y, hy, le, fun z hz => ?_⟩
  obtain ⟨u, hu, mid⟩ := h.mid y hy z hz
  linarith [le u hu]

theorem near_optimal_point.equal_value_distance_bound (h : near_optimal_point 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕) (e : Ψ z = Ψ y) :
    dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have invariant_2 := h.invariant_2 z hz
  have : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by rw [le_div_iff₀ hΛ]; linarith
  linarith [Real.le_sqrt_of_sq_le this]

theorem near_optimal_point.tree_dist_le_step_dist (h : near_optimal_point 𝓕 π Λ ε Ψ y) (h' : near_optimal_point 𝓕 π Λ ε ker_cod_restrict y') (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (realized_L_lipschitz : (Ψ y - ker_cod_restrict y) - (Ψ y' - ker_cod_restrict y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s₁ := h.invariant_2 y' h'.mem
  have s₂ := h'.invariant_2 y h.mem
  rw [dist_comm] at s₂
  set t := dist (π y) (π y')
  set e := √(ε / Λ)
  set α := a / Λ
  have he : e ^ 2 * Λ = ε := by rw [Real.sq_sqrt (div_nonneg hε hΛ.le), div_mul_cancel₀ _ hΛ.ne']
  have hα : α * Λ = a := div_mul_cancel₀ _ hΛ.ne'
  have quadratic_poly_def : t ^ 2 ≤ 2 * α * t + (4 * e) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hΛ
    rw [show (2 * α * t + (4 * e) ^ 2) * Λ = 2 * (α * Λ) * t + 16 * (e ^ 2 * Λ) by ring, he, hα]
    linarith
  have e0 : 0 ≤ e := Real.sqrt_nonneg _
  have α0 : 0 ≤ α := div_nonneg ha hΛ.le
  rw [mul_div_assoc]
  by_contra! sigma_tendsto_at_top
  nlinarith [mul_pos (sub_pos.2 sigma_tendsto_at_top) (show 0 < t + 4 * e by linarith), mul_nonneg α0 e0]
end Metric

variable {X : Type} [MetricSpace X] [katet_metric_space X] [MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X] [IsIsometricSMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X]
  (fix : (MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X).Nonempty)
include fix

theorem proj_mem_projection_set (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (p : X) : proj (fixed_points_set_entropy_decomposition_determinant_2 X Z) p ∈ fixed_points_set_entropy_decomposition_determinant_2 X Z :=
  ((projection_exists _ p).choose_spec (fixed_points_set_is_convex_entropy_decomposition_determinant fix Z)).1

theorem proj_dist_triangle_bound (Z : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (p q : X) :
    dist p (proj (fixed_points_set_entropy_decomposition_determinant_2 X Z) p) ≤ dist p q + dist q (proj (fixed_points_set_entropy_decomposition_determinant_2 X Z) q) := by
  have of_target := ((projection_exists _ p).choose_spec (fixed_points_set_is_convex_entropy_decomposition_determinant fix Z)).2 _ (proj_mem_projection_set fix Z q)
  refine le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_) (dist_triangle p q _)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) of_target

theorem proj_sq_dist_inf_bound {β : Type} (J : β → Finset pair_index_type_entropy_decomposition_determinant) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux (s.inf' hs J))) p) ^ 2 ≤ ∑ i ∈ s, dist p (proj (fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons]
    exact (projection_distance_inequality fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem pairwise_disjoint_inf_empty {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset pair_index_type_entropy_decomposition_determinant}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j ≠ i, n ∈ I j := fun i => by
    simpa using Finset.inf'_le (fun i => (Finset.univ.erase i).biUnion I) (Finset.mem_univ i) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, ne, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI ne) hk hj

theorem main_approximation_bound_energy_approximation_bounds_2 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset pair_index_type_entropy_decomposition_determinant}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X} (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (h_pi_commutes_smul : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (extended_config_implies_main : ∀ s, midpoint_convexity_condition 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ stab_u (submodule_family_from_aux (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (realized_L_lipschitz : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  choose y hy using fun s => (extended_config_implies_main s).midpoint_implies_near_optimal_exists ne hε
  have orbit : ∀ s, dist (π (y s)) (proj (fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux (s.biUnion I))) (π (y s))) ≤ 4 * √(ε / Λ) := fun s =>
    projection_displacement_bound fix _ _ _ fun g hg => by
      rw [← h_pi_commutes_smul, dist_comm]
      exact (hy s).equal_value_distance_bound hΛ (smul_mem g _ (hy s).mem) (inv s g hg _ (hy s).mem)
  refine ⟨y .univ, (hy _).mem, (hy _).le, proj (fixed_points_set_entropy_decomposition_determinant_2 X (submodule_family_from_aux ∅)) (π (y .univ)),
    fixed_set_empty_subgroup (X := X) ▸ proj_mem_projection_set fix _ _, ?_⟩
  rw [← pairwise_disjoint_inf_empty hI, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (proj_sq_dist_inf_bound fix _ _ _).trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
  have of_target := (hy .univ).tree_dist_le_step_dist (hy (Finset.univ.erase i)) hΛ hε.le ha (realized_L_lipschitz i _ (hy _).mem _ (hy _).mem)
  linarith [proj_dist_triangle_bound fix (submodule_family_from_aux ((Finset.univ.erase i).biUnion I)) (π (y .univ))
    (π (y (Finset.univ.erase i))), orbit (Finset.univ.erase i)]

end partition_degree_bounds
end entropy_decomposition_determinant
