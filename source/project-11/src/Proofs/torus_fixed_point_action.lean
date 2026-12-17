module

public import Proofs.interval_endpoint_defs
public import Proofs.approximate_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime]

abbrev alg_closure_zmod_p_probabilistic_independence_bounds (p : ℕ) [Fact p.Prime] := admissible_structure_entropy_decomposition_determinant (AlgebraicClosure (ZMod p))

namespace dense_module_embedding
variable {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem invFun_of_is_identity (v : OnePoint (ZMod p)) : Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) (onepoint_embedding_zmodp_to_k p v) = v :=
  Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective v

theorem one_point_lipschitz (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (map_fiber_function p N z s) (map_fiber_function p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [map_fiber_function, Finset.sum_map, invFun_of_is_identity] using dist_agg_le_sum_dist p (N.map (onepoint_embedding_zmodp_to_k p))
    (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (fun v => z' (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s)

theorem sum_congr_left (h : ∀ v ∈ N, z v = z' v) (s) : map_fiber_function p N z s = map_fiber_function p N z' s :=
  dist_le_zero.1 ((one_point_lipschitz N z z' s).trans_eq (Finset.sum_eq_zero fun v boolean_component_weight => by rw [h v boolean_component_weight, dist_self]))

theorem one_point_shift_additivity {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v)) (c : ℝ≥0) (s) :
    map_fiber_function p N (fun v => z v ⊞₂ c • n) s = map_fiber_function p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have step_bound_transfer : ∀ v ∈ N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p), step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) := fun v boolean_component_weight => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [invFun_of_is_identity]
    exact hk u hu
  simpa only [map_fiber_function, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    shift_linearity_of_construction p _ _ (onepoint_embedding_zmodp_to_k p s) hn step_bound_transfer fun _ => c
end dense_module_embedding
open dense_module_embedding

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
theorem one_point_group_action_compat (g : equiv_relabeling_as_monodromy_matrix) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • map_fiber_function p N z s = map_fiber_function p N (fun v => g • z v) s :=
  (agg_commutes_with_hom p _ _ _ (W.act.hom g) (W.log_bound_invariant g Unit)).symm
theorem fixed_point_set_nonempty_probabilistic_independence_bounds_2 (S : Set equiv_relabeling_as_monodromy_matrix) : convex_cone_class {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(fixed_point_set_nonempty_closed S).1, (fixed_point_set_nonempty_closed S).2, fun N z s hz g hg => by
    rw [one_point_group_action_compat]
    exact sum_congr_left N (fun v boolean_component_weight => hz v boolean_component_weight g hg) s⟩
theorem independent_set_nonempty_probabilistic_independence_bounds {Γ : Type} (Z : product_finite_type → Γ) : convex_cone_class {y : W.M.F | stabilizer_of_fixed_point Z y} := fixed_point_set_nonempty_probabilistic_independence_bounds_2 {g | loc_rename g Z = Z}
theorem one_point_dense_shift [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : product_finite_type → Γ} {Z : product_finite_type → Δ} (hT : uniform_random_variable T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, stabilizer_of_fixed_point Z (y v)) (c : ℝ≥0) (s) :
    map_fiber_function p N (fun v => y v ⊞₂ c • kernel_quotient_path_construction W T) s = map_fiber_function p N y s ⊞₂ ((N.card : ℝ≥0) * c) • kernel_quotient_path_construction W T := by
  obtain ⟨B, hB, morphism_evaluation_at_points⟩ := hT.indep_exists_block h
  rw [← hB.top]
  exact one_point_shift_additivity N B.H_dominates_image (fun v boolean_component_weight => partition_block.transform_vanishes_when_s_zero ((hy v boolean_component_weight).sqrt_2 morphism_evaluation_at_points)) c s

theorem dense_module_embedding.orbit_closure_subgroup (g : ℕ → equiv_relabeling_as_monodromy_matrix) :
    product_cone_class {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, smul_zero_eq_zero_indexed_family_kernel_2] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (normed_smul_metric_space.continuous_nnreal_smul.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, smul_add_2, Function.comp_def] using
      (infop_continuous.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, of_target⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v boolean_component_weight => tendsto_iff_dist_tendsto_zero.1 (h v boolean_component_weight)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [one_point_group_action_compat]
    exact one_point_lipschitz N _ _ s

namespace admissible_data_probabilistic_independence_bounds
variable (B : admissible_data_probabilistic_independence_bounds p W.M) (g : equiv_relabeling_as_monodromy_matrix)
theorem action_preserves_weight (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = finite_strict_complete_distance.log_cubed_bound S := (W.log_bound_invariant g ι _).trans (B.log_cubed_bound ι S)
def move : admissible_data_probabilistic_independence_bounds p W.M := { B with φ := (W.act.hom g).comp B.φ, log_cubed_bound := B.action_preserves_weight g }
theorem move_f_eq_smul (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (smul_zero_eq_zero_indexed_family_kernel_2 g).symm]
theorem move_h_eq_smul (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (smul_zero_eq_zero_indexed_family_kernel_2 g).symm]
end admissible_data_probabilistic_independence_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds
