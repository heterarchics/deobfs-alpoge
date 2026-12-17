module
public import Proofs.schmidt_decomposition_approximation
import Proofs.quadratic_lipschitz_asymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
theorem C_expression (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → indexed_integer_family_abbrev) z (α γ : σ) w (𝔭 : transcendental_witness), α ≠ γ →
    R.indexed_family_independence Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.base_change_data R →
    interleave_condition (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ low_level_map_evaluation_maps_and_complement_decomposition_3, R.equidistribution_bound_probabilistic_independence_bounds (𝔭.four_point_cayley_matrix (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_3) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.four_point_cayley_matrix (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (p_adic_norm_formula (S.K Z w) ^ 2 - (lift_sum_formula R.n S.κ (fun j => w (α, j)) -
          lift_sum_formula R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.choose_bounded_ideal_data.eval_right_branch 𝔭 x (S.choose_bounded_ideal_data.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 kernel_nonzero one_point_weighted_sum_probabilistic_independence_bounds hz h_intro_var_8 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, ultrafilter_growth_data.tendsto_R_J_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
    linarith [Real.log_nonneg left_kernel_of_one_minus_eps]
  have e2 : (0 : ℝ) < ε / 2 := half_pos hε
  have inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : Tendsto (fun k : ℕ => √(2 * (lift_sum_formula R.n S.κ (fun j => w (α, j)) -
      lift_sum_formula R.n S.κ fun j => w (γ, j))
      / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (2 * (lift_sum_formula R.n S.κ (fun j => w (α, j)) -
      lift_sum_formula R.n S.κ fun j => w (γ, j)))).sqrt
  have good_dim : Tendsto (fun k : ℕ => 𝔭.depth R * ((lift_sum_formula R.n S.κ (fun j => w (α, j)) -
      lift_sum_formula R.n S.κ fun j => w (γ, j)) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (lift_sum_formula R.n S.κ (fun j => w (α, j)) -
      lift_sum_formula R.n S.κ fun j => w (γ, j))).const_mul (𝔭.depth R)
  obtain ⟨k, hk₁, hk₂⟩ := ((sq.eventually (gt_mem_nhds e2)).and (good_dim.eventually (gt_mem_nhds
      e2))).exists
  have drop_prefix_x : Tendsto (fun a => dist (S.K Z w) (S.is_rat_trunc a (S.K Z w))) atTop (𝓝 0) := by
    simpa [dist_comm] using (S.trunc_tendsto (S.K Z w)).dist (tendsto_const_nhds (x := S.K Z w))
  have tl' : Tendsto (fun a => 𝔭.depth R * (((k : ℝ) + 3) * dist (S.K Z w) (S.is_rat_trunc a (S.K Z w)) *
      p_adic_norm_formula (S.K Z w))) atTop (𝓝 0) := by
    simpa using ((drop_prefix_x.const_mul ((k : ℝ) + 3)).mul_const (p_adic_norm_formula (S.K Z w))).const_mul (𝔭.depth R)
  obtain ⟨a, ha₁, ha₂⟩ := ((drop_prefix_x.eventually (gt_mem_nhds e2)).and (tl'.eventually (gt_mem_nhds
      e2))).exists
  obtain ⟨x, hx, hb⟩ := arithmetic_config_height.approximate_function (S := S) hn kernel_nonzero one_point_weighted_sum_probabilistic_independence_bounds hz' h_intro_var_8 hw hL k a
  refine ⟨x, by linarith, ?_⟩
  show _ ≤ 𝔭.depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch x ((S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).ν (S.K Z w))
  nlinarith [hb, hk₂, ha₂]

private theorem sequence_member_has_radius {x : S.weighted_l1_ball} {y : ℕ → S.A.M.F} (h : S.structure_lt_m y x) (i : ℕ) : ∃ ρ,
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ρ :=
  let ⟨ρ, hρ, _⟩ := h.1.range
  ⟨ρ i, hρ i⟩

private theorem triple_operation_lipschitz {a b c a' b' c' : S.A.M.F} (ha : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations a ρ) (hb : ∃ ρ,
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations b ρ)
    (hc : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations c ρ) (ha' : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations a' ρ) (hb' : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations b' ρ)
    (hc' : ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations c' ρ) {l : ℝ} (hl : 0 ≤ l) :
    normed_smul_metric_space.p_adic_norm_formula (S.three_way_shifted_sum a b c) / l - normed_smul_metric_space.p_adic_norm_formula (S.three_way_shifted_sum a' b' c') / l ≤ dist a a' / l + dist b b' / l +
        dist c c' / l ∧
    normed_smul_metric_space.p_adic_norm_formula (S.three_way_shifted_sum a b c) / l ≤ normed_smul_metric_space.p_adic_norm_formula a / l + normed_smul_metric_space.p_adic_norm_formula b / l + normed_smul_metric_space.p_adic_norm_formula c / l := by
  have h_frobenius_convergence : ∀ {u v t : S.A.M.F}, (∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations u ρ) → (∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations v ρ) → (∃ ρ,
      matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations t ρ) →
      ∀ e : Fin 3, ∃ ρ, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![u, v, t] e) ρ := fun hu boolean_component_weight ht e => by
    fin_cases e
    exacts [hu, boolean_component_weight, ht]
  have s0 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  obtain ⟨h₁, h₂⟩ := lipschitz_and_norm_bound_measure_minkowski_constructions_2 S.A.mass injective_of_embedding (h_frobenius_convergence ha hb hc) (h_frobenius_convergence ha' hb' hc') s0
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h₁ h₂
  rw [← sub_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ hl, div_le_div_of_nonneg_right h₂ hl⟩
  have three_way_shifted_sum := dist_triangle (mackey_point_evaluation S.A.mass (projective_three_points ℚ) ![a, b, c] (0, 1)) (mackey_point_evaluation S.A.mass (projective_three_points ℚ) ![a', b',
      c'] (0, 1)) 0
  simp only [normed_smul_metric_space.p_adic_norm_formula, mirror_pair_structure.three_way_shifted_sum]
  linarith

theorem triple_limit_convergence {x y z : S.X} {x' y' z'} (hx : S.structure_lt_m x' x.1) (hy : S.structure_lt_m y' y.1) (hz : S.structure_lt_m z'
    z.1) :
    Tendsto (fun i => normed_smul_metric_space.p_adic_norm_formula (S.three_way_shifted_sum (x' i) (y' i) (z' i)) /
        S.lam i) (R.U : Filter ℕ) (𝓝 (S.separable_element x y z)) := by
  set f := fun i => normed_smul_metric_space.p_adic_norm_formula (S.three_way_shifted_sum (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
  have existence_algebraic_additive_map : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have left_right_mul := fun (u : S.X) i => S.sequence_member_has_radius (S.rep_satisfies_relation u) i
  have tower_one_lower_bound : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ (normed_smul_metric_space.p_adic_norm_formula x.1 + 1) + (normed_smul_metric_space.p_adic_norm_formula y.1 + 1) +
      (normed_smul_metric_space.p_adic_norm_formula z.1 + 1) := by
    filter_upwards [(structure_lt_m.tendsto_norm_smul_seq (S.rep_satisfies_relation x)).1.eventually_le_const (lt_add_one _),
      (structure_lt_m.tendsto_norm_smul_seq (S.rep_satisfies_relation y)).1.eventually_le_const (lt_add_one _),
      (structure_lt_m.tendsto_norm_smul_seq (S.rep_satisfies_relation z)).1.eventually_le_const (lt_add_one _)] with i h₁ h₂ h₃
    rw [abs_of_nonneg (div_nonneg (norm_nonneg_normed_cone_structure_3 _) (existence_algebraic_additive_map i))]
    have := (S.triple_operation_lipschitz (left_right_mul x i) (left_right_mul y i) (left_right_mul z i) (left_right_mul x i) (left_right_mul y i) (left_right_mul z i) (existence_algebraic_additive_map i)).2
    linarith
  have lim : Tendsto f (R.U : Filter ℕ) (𝓝 (S.separable_element x y z)) := tendsto_to_supremum R.U tower_one_lower_bound
  have val_power_bound : Tendsto (fun i => dist (x' i) (S.rep x i) / S.lam i + dist (y' i) (S.rep y i) /
      S.lam i +
      dist (z' i) (S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using ((structure_lt_m.lift_distance_convergence hx (S.rep_satisfies_relation x)).add (structure_lt_m.lift_distance_convergence hy (S.rep_satisfies_relation y))).add
      (structure_lt_m.lift_distance_convergence hz (S.rep_satisfies_relation z))
  have Z_satisfies_relation : Tendsto (fun i => normed_smul_metric_space.p_adic_norm_formula (S.three_way_shifted_sum (x' i) (y' i) (z' i)) / S.lam i -
      f i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) val_power_bound
    have up := (S.triple_operation_lipschitz (S.sequence_member_has_radius hx i) (S.sequence_member_has_radius hy i) (S.sequence_member_has_radius hz i) (left_right_mul x i) (left_right_mul y
        i) (left_right_mul z i)
      (existence_algebraic_additive_map i)).1
    have down := (S.triple_operation_lipschitz (left_right_mul x i) (left_right_mul y i) (left_right_mul z i) (S.sequence_member_has_radius hx i) (S.sequence_member_has_radius hy i)
        (S.sequence_member_has_radius hz i)
      (existence_algebraic_additive_map i)).1
    rw [dist_comm (S.rep x i), dist_comm (S.rep y i), dist_comm (S.rep z i)] at down
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨up, by linarith⟩
  simpa using Z_satisfies_relation.add lim
theorem triple_limit_lipschitz (x y z x' y' z' : S.X) : S.separable_element x y z - S.separable_element x' y' z' ≤ dist x x' + dist y y' +
    dist z z' := by
  have existence_algebraic_additive_map : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have left_right_mul := fun (u : S.X) i => S.sequence_member_has_radius (S.rep_satisfies_relation u) i
  have val_power_bound := ((structure_lt_m.lift_distance_convergence (S.rep_satisfies_relation x) (S.rep_satisfies_relation x')).add (structure_lt_m.lift_distance_convergence (S.rep_satisfies_relation y)
    (S.rep_satisfies_relation y'))).add (structure_lt_m.lift_distance_convergence (S.rep_satisfies_relation z) (S.rep_satisfies_relation z'))
  exact le_of_tendsto_of_tendsto' ((S.triple_limit_convergence (S.rep_satisfies_relation x) (S.rep_satisfies_relation y) (S.rep_satisfies_relation z)).sub
    (S.triple_limit_convergence (S.rep_satisfies_relation x') (S.rep_satisfies_relation y') (S.rep_satisfies_relation z'))) val_power_bound fun i =>
    (S.triple_operation_lipschitz (left_right_mul x i) (left_right_mul y i) (left_right_mul z i) (left_right_mul x' i) (left_right_mul y' i) (left_right_mul z' i) (existence_algebraic_additive_map i)).1
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
