module

public import Proofs.siegel_lemma_data
import Proofs.quadratic_lipschitz_asymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)
theorem approximation_depth_bound (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) z (α γ : σ) w (𝔭 : place_type_measure_minkowski_constructions), α ≠ γ →
    R.indexed_family_independence Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.valid_encoding_structure_conditional_midpoint_protocol R →
    interleave_condition (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ low_level_map_evaluation_maps_and_complement_decomposition_2, R.distribution_approximation (𝔭.submodule_2 (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_2) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.submodule_2 (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (norm_from_origin (S.K Z w) ^ 2 - (top_val R.n S.κ (fun j => w (α, j)) - top_val R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.local_form_existence.eval_right_branch 𝔭 x (S.local_form_existence.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 kernel_nonzero morphism_evaluation_at_points hz h_intro_var_10 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
    linarith [Real.log_nonneg left_kernel_of_one_minus_eps]
  set m := top_val R.n S.κ (fun j => w (α, j)) - top_val R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.is_unit_dilation a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.flow_tendsto_to_point (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * norm_from_origin (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, of_target, cauchy_schwarz_inequality_bilinear_form_inequalities⟩ := arithmetic_config_height.borel_step (S := S) hn kernel_nonzero morphism_evaluation_at_points hz' h_intro_var_10 hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) cauchy_schwarz_inequality_bilinear_form_inequalities⟩

private theorem triple_closure_under_relation {x y z : S.A.M.F} (hx : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x ρ) (hy : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ)
    (hz : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z ρ) (v : Fin 3) : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem homogeneous_eval_membership_relation.approximation_step_frobenius_approximation_convergence {x : S.weighted_l1_ball} {y} (h : S.homogeneous_eval_membership_relation y x) (i : ℕ) : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem triple_distance_energy_inequality {x y z u v w : S.weighted_l1_ball} {x' y' z' u' v' w'} (hx : S.homogeneous_eval_membership_relation x' x) (hy : S.homogeneous_eval_membership_relation y' y)
    (hz : S.homogeneous_eval_membership_relation z' z) (hu : S.homogeneous_eval_membership_relation u' u) (frame_derivative_formula : S.homogeneous_eval_membership_relation v' v) (hw : S.homogeneous_eval_membership_relation w' w) (i : ℕ) :
    normed_smul_metric_space.norm_from_origin (S.triangular_map (x' i) (y' i) (z' i)) / S.lam i - normed_smul_metric_space.norm_from_origin (S.triangular_map (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    normed_smul_metric_space.norm_from_origin (S.triangular_map (x' i) (y' i) (z' i)) / S.lam i ≤
      normed_smul_metric_space.norm_from_origin (x' i) / S.lam i + normed_smul_metric_space.norm_from_origin (y' i) / S.lam i + normed_smul_metric_space.norm_from_origin (z' i) / S.lam i := by
  have realized_L_lipschitz := diagram_eval_lipschitz_bound S.A.mass injective_of_embedding (S.triple_closure_under_relation (homogeneous_eval_membership_relation.approximation_step_frobenius_approximation_convergence S hx i) (homogeneous_eval_membership_relation.approximation_step_frobenius_approximation_convergence S hy i) (homogeneous_eval_membership_relation.approximation_step_frobenius_approximation_convergence S hz i))
    (S.triple_closure_under_relation (homogeneous_eval_membership_relation.approximation_step_frobenius_approximation_convergence S hu i) (homogeneous_eval_membership_relation.approximation_step_frobenius_approximation_convergence S frame_derivative_formula i) (homogeneous_eval_membership_relation.approximation_step_frobenius_approximation_convergence S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at realized_L_lipschitz
  have triangular_map := dist_triangle (S.triangular_map (x' i) (y' i) (z' i)) (S.triangular_map (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 triangular_map).trans realized_L_lipschitz.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right realized_L_lipschitz.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem tendsto_normalized_triple_eval {x y z : S.weighted_l1_ball} {x' y' z'} (hx : S.homogeneous_eval_membership_relation x' x) (hy : S.homogeneous_eval_membership_relation y' y) (hz : S.homogeneous_eval_membership_relation z' z) :
    Tendsto (fun i => normed_smul_metric_space.norm_from_origin (S.triangular_map (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (ultrafilter_limit_ennreal R.U fun i => normed_smul_metric_space.norm_from_origin (S.triangular_map (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((homogeneous_eval_membership_relation.tendsto_evaluation_at_limit hx).1.add (homogeneous_eval_membership_relation.tendsto_evaluation_at_limit hy).1).add (homogeneous_eval_membership_relation.tendsto_evaluation_at_limit hz).1
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U (C := normed_smul_metric_space.norm_from_origin x + normed_smul_metric_space.norm_from_origin y + normed_smul_metric_space.norm_from_origin z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) (Nat.cast_nonneg _))]
  exact (triple_distance_energy_inequality hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem limit_difference_bounded_by_distances {x y z u v w : S.weighted_l1_ball} {x' y' z' u' v' w'} (hx : S.homogeneous_eval_membership_relation x' x) (hy : S.homogeneous_eval_membership_relation y' y)
    (hz : S.homogeneous_eval_membership_relation z' z) (hu : S.homogeneous_eval_membership_relation u' u) (frame_derivative_formula : S.homogeneous_eval_membership_relation v' v) (hw : S.homogeneous_eval_membership_relation w' w) :
    (ultrafilter_limit_ennreal R.U fun i => normed_smul_metric_space.norm_from_origin (S.triangular_map (x' i) (y' i) (z' i)) / S.lam i) -
      (ultrafilter_limit_ennreal R.U fun i => normed_smul_metric_space.norm_from_origin (S.triangular_map (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendsto_normalized_triple_eval hx hy hz).sub (tendsto_normalized_triple_eval hu frame_derivative_formula hw))
    (((homogeneous_eval_membership_relation.distance_tendsto hx hu).add (homogeneous_eval_membership_relation.distance_tendsto hy frame_derivative_formula)).add (homogeneous_eval_membership_relation.distance_tendsto hz hw))
    fun i => (triple_distance_energy_inequality hx hy hz hu frame_derivative_formula hw i).1

theorem tendsto_to_defined_limit {x y z : S.X} {x' y' z'} (hx : S.homogeneous_eval_membership_relation x' x.1) (hy : S.homogeneous_eval_membership_relation y' y.1) (hz : S.homogeneous_eval_membership_relation z' z.1) :
    Tendsto (fun i => normed_smul_metric_space.norm_from_origin (S.triangular_map (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.box_kernel_intersection x y z)) := by
  have le := limit_difference_bounded_by_distances hx hy hz (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval y) (S.rep_satisfies_homogeneous_polynomial_eval z)
  have ge := limit_difference_bounded_by_distances (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval y) (S.rep_satisfies_homogeneous_polynomial_eval z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [box_kernel_intersection, le_antisymm ge le]
  exact tendsto_normalized_triple_eval hx hy hz
theorem limit_function_lipschitz (x y z x' y' z' : S.X) : S.box_kernel_intersection x y z - S.box_kernel_intersection x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  limit_difference_bounded_by_distances (S.rep_satisfies_homogeneous_polynomial_eval x) (S.rep_satisfies_homogeneous_polynomial_eval y) (S.rep_satisfies_homogeneous_polynomial_eval z) (S.rep_satisfies_homogeneous_polynomial_eval x') (S.rep_satisfies_homogeneous_polynomial_eval y') (S.rep_satisfies_homogeneous_polynomial_eval z')
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
