module

public import Proofs.interval_indicator_bounds
public import Proofs.probabilistic_independence_bounds_6

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds (F H theta_log_map φ)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (partition_block gamma_condition closed_convex_cone_with_fib closed_convex_cone_pair_with_fib stabilizer_of_coloring Indep)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (saturation_set equiv_relabeling_as_monodromy_matrix proper_analytic_action_data common_fixed_set_nonempty_closed smul_add_distributive smul_zero_eq_zero_indexed_family_kernel_3)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (sum_congr_probabilistic_independence_bounds commorphism_preserves_weighted_sum sum_add_smul_eq sum_dist_le_sum_dist proportional_entries_from loc_action)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (implies_block_move_decomposition weight_inverse_exists)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime]

abbrev alg_closure_zmod_p_probabilistic_independence_bounds (p : ℕ) [Fact p.Prime] := admissible_structure_entropy_decomposition_determinant (AlgebraicClosure (ZMod p))

namespace dense_module_embedding

variable {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

theorem sum_map_lipschitz (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (fibonacci_map_zmod_p p N z s) (fibonacci_map_zmod_p p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (sum_dist_le_sum_dist p _ _ _ _).trans (le_of_eq ?_)
  rw [Finset.sum_map]
  simp only [Function.leftInverse_invFun (proportional_entries_from p).injective _]

theorem sum_map_congruence (h : ∀ v ∈ N, z v = z' v) (s) : fibonacci_map_zmod_p p N z s = fibonacci_map_zmod_p p N z' s := by
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  simp only [Function.leftInverse_invFun (proportional_entries_from p).injective w, h w hw]

theorem sum_map_translation_linearity {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v))
    (c : ℝ≥0) (s) :
    fibonacci_map_zmod_p p N (fun v => z v ⊞₂ c • n) s = fibonacci_map_zmod_p p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hk' : ∀ v ∈ N.map (proportional_entries_from (K := positive_valuation_set p) p),
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) v)) := by
    rintro _ boolean_component_weight; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    simpa [Function.leftInverse_invFun (proportional_entries_from p).injective w] using hk w hw
  unfold fibonacci_map_zmod_p
  rw [sum_add_smul_eq p _ _ _ hn hk' fun _ => c]
  simp [Finset.sum_const, Finset.card_map, nsmul_eq_mul]

end dense_module_embedding

open dense_module_embedding

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

theorem sum_map_equivariance (g : equiv_relabeling_as_monodromy_matrix) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • fibonacci_map_zmod_p p N z s = fibonacci_map_zmod_p p N (fun v => g • z v) s :=
  (commorphism_preserves_weighted_sum _ _ _ _ (W.act.hom g) (W.log_bound_invariant g Unit)).symm

theorem fixed_point_set_nonempty_probabilistic_independence_bounds_3 (S : Set equiv_relabeling_as_monodromy_matrix) : closed_convex_cone_with_fib {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(common_fixed_set_nonempty_closed S).1, (common_fixed_set_nonempty_closed S).2, fun N z s hz g hg => by
    rw [sum_map_equivariance]; exact dense_module_embedding.sum_map_congruence N (fun v boolean_component_weight => hz v boolean_component_weight g hg) s⟩

theorem fiber_nonempty_probabilistic_independence_bounds {Γ : Type} (Z : saturation_set → Γ) : closed_convex_cone_with_fib {y : W.M.F | stabilizer_of_coloring Z y} :=
  fixed_point_set_nonempty_probabilistic_independence_bounds_3 {g | loc_action g Z = Z}

theorem sum_map_translation_with_independent [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : saturation_set → Γ} {Z : saturation_set → Δ} (hT : proper_analytic_action_data T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (c : ℝ≥0) (s) :
    fibonacci_map_zmod_p p N (fun v => y v ⊞₂ c • gamma_condition W T) s = fibonacci_map_zmod_p p N y s ⊞₂ ((N.card : ℝ≥0) * c) • gamma_condition W T := by
  obtain ⟨B, hB, hoff⟩ := hT.dep_surjective_index h
  rw [← hB.top (W := W)]
  exact dense_module_embedding.sum_map_translation_linearity N (partition_block.weight_inverse_exists B) (fun v boolean_component_weight => partition_block.implies_block_move_decomposition ((hy v boolean_component_weight).identity_lift_in_equivalence_class hoff)) c s

theorem dense_module_embedding.orbit_closure_pair_nonempty (g : ℕ → equiv_relabeling_as_monodromy_matrix) :
    closed_convex_cone_pair_with_fib {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h => ?_, fun x x' y y' hx hy => ?_, ?_, fun N z z' s h => ?_⟩
  · simpa only [Set.mem_ofPred_eq, smul_zero_eq_zero_indexed_family_kernel_3] using tendsto_const_nhds
  · simp only [Set.mem_ofPred_eq, smul_comm _ c x] at h ⊢
    exact ((normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [Set.mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hx.add hy)
    rw [smul_add_distributive]; exact normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _
  · refine isClosed_of_closure_subset fun q hq => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨q', hq', hd⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    linarith [hd.1, hd.2, hK n hn]
  · simp only [Set.mem_ofPred_eq] at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_finsetSum N fun v boolean_component_weight => tendsto_iff_dist_tendsto_zero.1 (h v boolean_component_weight))
    rw [sum_map_equivariance]; exact dense_module_embedding.sum_map_lipschitz N _ _ s

namespace admissible_data_probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds

variable (B : admissible_data_probabilistic_independence_bounds p W.M) (g : equiv_relabeling_as_monodromy_matrix)

theorem move_preserves_fourier_mellin_transform (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    finite_strict_complete_distance.theta_log_map (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = finite_strict_complete_distance.theta_log_map S :=
  (W.log_bound_invariant g ι _).trans (B.theta_log_map ι S)

def move : admissible_data_probabilistic_independence_bounds p W.M := { B with φ := (W.act.hom g).comp B.φ, theta_log_map := B.move_preserves_fourier_mellin_transform g }

theorem move_F_action (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold admissible_data_probabilistic_independence_bounds.F; split_ifs; exacts [rfl, (smul_zero_eq_zero_indexed_family_kernel_3 g).symm]

theorem move_H_action (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold admissible_data_probabilistic_independence_bounds.H; split_ifs; exacts [rfl, (smul_zero_eq_zero_indexed_family_kernel_3 g).symm]

end admissible_data_probabilistic_independence_bounds

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
