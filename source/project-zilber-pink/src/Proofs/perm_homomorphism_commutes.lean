module
public import Proofs.sieve_truncated_sequence
public import Proofs.renaming_group_projection
public import Proofs.probabilistic_independence_4
import Proofs.onepoint_probabilistic_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section Field
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W)

theorem map_commutes_with_partial_sum_additive_combinatorics_sieve (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.core_morphism_map (probabilistic_independence_bounds.average_in_convex_set u N) = probabilistic_independence_bounds.average_in_convex_set (fun i => c.core_morphism_map (u i)) N := by
  induction N with
  | zero => exact c.zero_probabilistic_independence_bounds
  | succ n ih =>
    show c.core_morphism_map (probabilistic_independence_bounds.average_in_convex_set u n ⊞₂ u n) = probabilistic_independence_bounds.average_in_convex_set (fun i => c.core_morphism_map (u i)) n ⊞₂ c.core_morphism_map (u n)
    rw [c.additive_probabilistic_independence_bounds, ih]

theorem map_commutes_with_list_foldr {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.core_morphism_map ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.core_morphism_map (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.zero_probabilistic_independence_bounds
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [c.additive_probabilistic_independence_bounds, ih]

theorem map_commutes_with_additive_combinatorics_sieve_2 (u : ℕ → c.W'.M.F) (N : ℕ) : c.core_morphism_map (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 u N) = scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => c.core_morphism_map (u i)) N := by
  unfold probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3
  rw [c.nnonneg_smul, map_commutes_with_partial_sum_additive_combinatorics_sieve]

theorem core_linear_map {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.core_morphism_map (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => c.core_morphism_map (u i) := map_commutes_with_list_foldr c s.toList u

theorem map_commutes_with_lift_eval {S : Subgroup equiv_relabeling_as_monodromy_matrix} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.core_morphism_map (Lift.random_group_action_step θ u i) = Lift.random_group_action_step θ (c.core_morphism_map u) i := by
  unfold Lift.random_group_action_step
  by_cases h : i < N <;> simp [h, c.map_preserves_group_smul]

theorem map_commutes_with_lift_sum_finite (S : Subgroup equiv_relabeling_as_monodromy_matrix) [Finite S] (u : c.W'.M.F) : c.core_morphism_map (Lift.proj_fixed_points S u) = Lift.proj_fixed_points S (c.core_morphism_map u) := by
  haveI : Fintype S := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * p_adic_norm_formula u ^ 2 / ε ^ 2)
  have valuation_bound_submodule_2 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have h1 := Lift.averaged_projection_variance_bound S (u := u) (R := p_adic_norm_formula u) le_rfl valuation_bound_submodule_2
  have h2 := Lift.averaged_projection_variance_bound S (u := c.core_morphism_map u) (R := p_adic_norm_formula u) (le_of_eq (c.embedding_preserves_gram_and_norm u u).2) valuation_bound_submodule_2
  have h3 := add_le_add h1 h2
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.core_morphism_map (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ u) N) = probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (c.core_morphism_map u)) N := by
    rw [map_commutes_with_additive_combinatorics_sieve_2]
    congr 1
    funext i
    exact map_commutes_with_lift_eval c θ u i
  have hd : dist (c.core_morphism_map (Lift.proj_fixed_points S u)) (Lift.proj_fixed_points S (c.core_morphism_map u)) ≤
      dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ u) N) (Lift.proj_fixed_points S u) +
        dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (c.core_morphism_map u)) N) (Lift.proj_fixed_points S (c.core_morphism_map u)) := by
    calc _ ≤ dist (c.core_morphism_map (Lift.proj_fixed_points S u)) (c.core_morphism_map (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ u) N)) +
          dist (c.core_morphism_map (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ u) N)) (Lift.proj_fixed_points S (c.core_morphism_map u)) := dist_triangle _ _ _
      _ = _ := by rw [c.core_map_is_isometry.dist_eq, dist_comm, hm]
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast valuation_bound_submodule_2
  have hb : 4 * p_adic_norm_formula u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ h_pos_n]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * p_adic_norm_formula u ^ 2 / N = 2 * (p_adic_norm_formula u ^ 2 / N + p_adic_norm_formula u ^ 2 / N) := by ring
  set a := dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ u) N) (Lift.proj_fixed_points S u)
  set b := dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (c.core_morphism_map u)) N) (Lift.proj_fixed_points S (c.core_morphism_map u))
  have ha : 0 ≤ a := dist_nonneg
  have hb' : 0 ≤ b := dist_nonneg
  have hab : a ^ 2 + b ^ 2 ≤ p_adic_norm_formula u ^ 2 / N + p_adic_norm_formula u ^ 2 / N := hθ
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hle : a + b ≤ ε := by nlinarith
  linarith

theorem map_commutes_with_local_zeta {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (u : c.W'.M.F) : c.core_morphism_map (preserves_truncation Z u) = preserves_truncation Z (c.core_morphism_map u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds u (half_pos hε)).and (Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds (c.core_morphism_map u) (half_pos hε))).exists
  haveI := Lift.lift_finite_index_set Z I
  calc dist (c.core_morphism_map (preserves_truncation Z u)) (preserves_truncation Z (c.core_morphism_map u))
      ≤ dist (c.core_morphism_map (preserves_truncation Z u)) (c.core_morphism_map (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) u)) +
          dist (c.core_morphism_map (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) u)) (preserves_truncation Z (c.core_morphism_map u)) := dist_triangle _ _ _
    _ = dist (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) u) (preserves_truncation Z u) +
          dist (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) (c.core_morphism_map u)) (preserves_truncation Z (c.core_morphism_map u)) := by
        rw [c.core_map_is_isometry.dist_eq, dist_comm, map_commutes_with_lift_sum_finite]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

theorem map_commutes_with_additive_combinatorics_sieve_3 (u : c.W'.M.F) : c.core_morphism_map (proj_onto_set u) = proj_onto_set (c.core_morphism_map u) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc (fun _ : saturation_set => ()) := ⟨∅, fun _ _ _ => rfl⟩
  rw [← barycenter_constant_eq_projection () u, ← barycenter_constant_eq_projection () (c.core_morphism_map u)]
  exact map_commutes_with_local_zeta c one_point_weighted_sum_probabilistic_independence_bounds u

theorem finset_construction (I : Finset pair_index_type_entropy_decomposition_determinant) : c.core_morphism_map (indexed_module_construction c.W' I) = indexed_module_construction W I := by
  show finite_strict_complete_distance.lift_filter_from_submodule c.φ (c.theta_log_map Unit) (c.W'.F (path_x.transcendence_degree ⊤ I)) = W.F (path_x.transcendence_degree ⊤ I)
  exact c.F _ (top_level_finset_satisfies_property I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W)

theorem map_commutes_with_construction_probabilistic_independence_bounds {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p e z s) = one_point_weighted_sum_probabilistic_independence_bounds p e (fun v => c.core_morphism_map (z v)) s := (sum_commutes_with_module_hom p he c.φ (c.theta_log_map Unit) z s).symm

end Char

end additive_combinatorics_sieve
