module

public import Proofs.combinatorial_variance_structure
public import Proofs.conditional_flow_lipschitz
public import Proofs.local_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

section conjecture_hypothesis_coercions
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
def morphism_evaluation_at_points {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  limit_of_frobenius_twists p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0) ((s : K) : OnePoint K)
end conjecture_hypothesis_coercions

def degree_triple : Fin 3 → ℕ := ![0, 2, 3]
def epsilon_bound_probabilistic_independence_bounds (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def epsilon_bound_v2 (η l : ℝ) : ℝ≥0 := (hi_embedding η l).toNNReal
def epsilon_bound_lo (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def linear_form_shift {m : ℕ} (E₁ E₂ : product_finite_type → ZMod m) (s : ℤ) : product_finite_type → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def metric_convex_combination {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure bounded_computable_fn (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  q : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  f : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  S_G_at_zero_is_zero : ∀ E, proper_analytic_action_data E → G 0 E = 0
  S_G_is : ∀ j ≤ n, eqv_and_measurable_structure (G j)
  h_le_refl : ∀ j ≤ n, Le (G j) (G j)
  g_negation_symmetry : ∀ j ≤ n, ∀ E, proper_analytic_action_data E → G j (fun ω => -E ω) = G j E
  cocycle_well_defined : ∀ j ≤ n, ∀ E E', proper_analytic_action_data E → proper_analytic_action_data E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  g_monotone_in_gamma : ∀ j ≤ n, Le (G j) (algebraic_zeros_property W)
  norm_moment_bound : ∀ j ≤ n, ∀ E, proper_analytic_action_data E → hermitian_norm (G j E) ^ 2 = j * eval_option_pl_u η ∧ moment_bound_double_factorial (G j E)
  lift_interpolation_properties : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, eqv_and_measurable_structure fun E => metric_convex_combination α (G j E) (G (j + 1) E)
  tower_eval_le_scaled : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => metric_convex_combination α (G j E) (G (j + 1) E)) (algebraic_zeros_property W)
  convex_comb_T_G_bounds : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, proper_analytic_action_data E → moment_bound_double_factorial (metric_convex_combination α (G j E) (G (j + 1) E)) ∧
    hermitian_norm (metric_convex_combination α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * eval_option_pl_u η ∧
    dist (metric_convex_combination α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * eval_option_pl_u η
  h_eqv_measurable : ∀ j < n, eqv_and_measurable_structure (q j)
  q_bounded_by_operator_norm : ∀ j < n, Le (q j) fun E => epsilon_bound_v2 η lam • algebraic_zeros_property W E
  cocycle_norm_bound : ∀ j < n, ∀ E, proper_analytic_action_data E → hermitian_norm (q j E) ≤ 2 * lam * √(n + 1)
  lifted_G_satisfies_condition : ∀ j < n, eqv_and_measurable_structure (f j)
  f_eval_valuation_le_one : ∀ j < n, Le (f j) (algebraic_zeros_property W)
  norm_sq_eq_log_p : ∀ j < n, ∀ E, proper_analytic_action_data E → hermitian_norm (f j E) ^ 2 = Real.log p + j * eval_option_pl_u η
  moment_bound : ∀ j < n, ∀ E₁ E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) → moment_bound_double_factorial (q j E₁ ⊞₂ epsilon_bound_v2 η lam • G j E₂)
  p_div_congruence : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (linear_form_shift E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • G j E₂ = q j (linear_form_shift E₁ E₂ s') ⊞₂ epsilon_bound_v2 η lam • G j E₂
  truncated_statement_p7 : ∀ j < n, ∀ (r : (product_finite_type → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) → ∀ E₁ E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (linear_form_shift E₁ E₂ (degree_triple v)) ⊞₂ lam.toNNReal • G j E₂
    let u := morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6
    is_nonpositive_on_special_set u ∧ step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η lam) u = q j (linear_form_shift E₁ E₂ 6) ⊞₂ epsilon_bound_v2 η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : product_finite_type → Δ) (y : Fin 3 → W.M.F), Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z → (∀ v, stabilizer_of_fixed_point Z (y v)) →
      morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) y 6
  h_nonpositive_field : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, proper_analytic_action_data E → is_nonpositive_on_special_set (closed_under W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (closed_under W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤ lam ^ 2 / ρ
  prob_indep_bound_4 : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') →
    proj_onto_config_range E (lam.toNNReal • algebraic_zeros_property W (linear_form_shift E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  truncated_statement_alpha_bound : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (eval_option_pl_u η) / k ≤ α → α ≤ 1 → proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    let x := fun v : Fin k => epsilon_bound_lo η lam • (metric_convex_combination α (G j (linear_form_shift E₁ E₂ (c v))) (G (j + 1) (linear_form_shift E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * hermitian_norm (x v)) ^ 2 - hermitian_norm (morphism_evaluation_at_points p c x s) ^ 2 ≤ 2 * k * lo η lam * (hi_embedding η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * epsilon_bound_lo η lam)⁻¹ • morphism_evaluation_at_points p c x s)
      (metric_convex_combination (α - 1 / k) (G j (linear_form_shift E₁ E₂ s)) (G (j + 1) (linear_form_shift E₁ E₂ s)) ⊞₂ metric_convex_combination (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * eval_option_pl_u η) / k
  distance_approximation_bound_convolution_shift_and_tower_norm_bounds : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    dist (morphism_evaluation_at_points p c (fun v => q j (linear_form_shift E₁ E₂ (c v)) ⊞₂ epsilon_bound_v2 η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (linear_form_shift E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • G j E₂)) ≤ 7 * lam * √(eval_option_pl_u η)

def bounded_computable_fn.galois_module_structure_galois_lattice_decomposition {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (T : bounded_computable_fn W n lam η) (j : ℕ) (α : ℝ) (E : product_finite_type → ZMod (p ^ n)) :
    W.M.F := metric_convex_combination α (T.G j E) (T.G (j + 1) E)

structure dense_embedding_data (witness_structure_algebraic_independence_closure : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (lam η : ℝ) where
  W : alg_closure_zmod_p_probabilistic_independence_bounds p
  [dense : W.IsDense]
  φ : W.M.tomatroid_structure_entropy_decomposition_determinant_2.Hom witness_structure_algebraic_independence_closure.M.tomatroid_structure_entropy_decomposition_determinant_2
  r_log_bound : ∀ S : W.M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := witness_structure_algebraic_independence_closure.M) (φ.app Unit S) = finite_strict_complete_distance.r_log_bound S
  map_preserves_group_smul : ∀ (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F), finite_strict_complete_distance.cone_maps_to_cone φ r_log_bound (g • y) = g • finite_strict_complete_distance.cone_maps_to_cone φ r_log_bound y
  cone_maps_eq : ∀ x : path_2 pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure → finite_strict_complete_distance.cone_maps_to_cone φ r_log_bound (W.F x) = witness_structure_algebraic_independence_closure.F x
  T : bounded_computable_fn W n lam η
attribute [instance] dense_embedding_data.dense
def dense_embedding_data.map_2 {witness_structure_algebraic_independence_closure : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (S : dense_embedding_data witness_structure_algebraic_independence_closure n lam η) (y : S.W.M.F) : witness_structure_algebraic_independence_closure.M.F := finite_strict_complete_distance.cone_maps_to_cone S.φ S.r_log_bound y

end entropy_decomposition_determinant.probabilistic_independence_bounds
