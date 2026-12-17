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
def span_scaled_element {m : ℕ} (E₁ E₂ : product_finite_type → ZMod m) (s : ℤ) : product_finite_type → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def metric_convex_combination {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure bounded_computable_fn (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  q : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  f : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  S_G_at_zero_is_zero : ∀ E, uniform_random_variable E → G 0 E = 0
  S_G_is : ∀ j ≤ n, eqv_and_measurable_structure (G j)
  h_le_refl : ∀ j ≤ n, Le (G j) (G j)
  g_negation_symmetry : ∀ j ≤ n, ∀ E, uniform_random_variable E → G j (fun ω => -E ω) = G j E
  cocycle_well_defined : ∀ j ≤ n, ∀ E E', uniform_random_variable E → uniform_random_variable E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  g_monotone_in_gamma : ∀ j ≤ n, Le (G j) (kernel_quotient_path_construction W)
  norm_moment_bound : ∀ j ≤ n, ∀ E, uniform_random_variable E → norm_from_origin (G j E) ^ 2 = j * eval_option_pl_u η ∧ moment_bound_double_factorial (G j E)
  lift_interpolation_properties : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, eqv_and_measurable_structure fun E => metric_convex_combination α (G j E) (G (j + 1) E)
  tower_eval_le_scaled : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => metric_convex_combination α (G j E) (G (j + 1) E)) (kernel_quotient_path_construction W)
  convex_comb_T_G_bounds : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, uniform_random_variable E → moment_bound_double_factorial (metric_convex_combination α (G j E) (G (j + 1) E)) ∧
    norm_from_origin (metric_convex_combination α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * eval_option_pl_u η ∧
    dist (metric_convex_combination α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * eval_option_pl_u η
  h_eqv_measurable : ∀ j < n, eqv_and_measurable_structure (q j)
  q_satisfies_indexed_norm_entropy_fiber_3 : ∀ j < n, Le (q j) fun E => epsilon_bound_v2 η lam • kernel_quotient_path_construction W E
  cocycle_norm_bound : ∀ j < n, ∀ E, uniform_random_variable E → norm_from_origin (q j E) ≤ 2 * lam * √(n + 1)
  lifted_G_satisfies_condition : ∀ j < n, eqv_and_measurable_structure (f j)
  f_eval_valuation_le_one : ∀ j < n, Le (f j) (kernel_quotient_path_construction W)
  norm_sq_eq_log_p : ∀ j < n, ∀ E, uniform_random_variable E → norm_from_origin (f j E) ^ 2 = Real.log p + j * eval_option_pl_u η
  moment_bound : ∀ j < n, ∀ E₁ E₂, uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) → moment_bound_double_factorial (q j E₁ ⊞₂ epsilon_bound_v2 η lam • G j E₂)
  p_div_congruence : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (span_scaled_element E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • G j E₂ = q j (span_scaled_element E₁ E₂ s') ⊞₂ epsilon_bound_v2 η lam • G j E₂
  truncated_statement_p7 : ∀ j < n, ∀ (r : (product_finite_type → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) → ∀ E₁ E₂, uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ lam.toNNReal • G j E₂
    let u := morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) x 6
    is_nonpositive_on_special_set u ∧ step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η lam) u = q j (span_scaled_element E₁ E₂ 6) ⊞₂ epsilon_bound_v2 η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : product_finite_type → Δ) (y : Fin 3 → W.M.F), Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z → (∀ v, stabilizer_of_fixed_point Z (y v)) →
      morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ morphism_evaluation_at_points p (fun v => (degree_triple v : ℤ)) y 6
  h_nonpositive_field : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (closed_under W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (closed_under W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤ lam ^ 2 / ρ
  prob_indep_bound_4 : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', uniform_random_variable (computable_pair_computable_function_closure_5_2 E E') →
    proj_onto_config_range E (lam.toNNReal • kernel_quotient_path_construction W (span_scaled_element E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  truncated_statement_alpha_bound : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (eval_option_pl_u η) / k ≤ α → α ≤ 1 → uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    let x := fun v : Fin k => epsilon_bound_lo η lam • (metric_convex_combination α (G j (span_scaled_element E₁ E₂ (c v))) (G (j + 1) (span_scaled_element E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * norm_from_origin (x v)) ^ 2 - norm_from_origin (morphism_evaluation_at_points p c x s) ^ 2 ≤ 2 * k * lo η lam * (hi_embedding η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * epsilon_bound_lo η lam)⁻¹ • morphism_evaluation_at_points p c x s)
      (metric_convex_combination (α - 1 / k) (G j (span_scaled_element E₁ E₂ s)) (G (j + 1) (span_scaled_element E₁ E₂ s)) ⊞₂ metric_convex_combination (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * eval_option_pl_u η) / k
  distance_approximation_bound_convolution_shift_and_tower_norm_bounds : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) →
    dist (morphism_evaluation_at_points p c (fun v => q j (span_scaled_element E₁ E₂ (c v)) ⊞₂ epsilon_bound_v2 η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (span_scaled_element E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • G j E₂)) ≤ 7 * lam * √(eval_option_pl_u η)

def bounded_computable_fn.galois_module_structure_galois_lattice_decomposition {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (T : bounded_computable_fn W n lam η) (j : ℕ) (α : ℝ) (E : product_finite_type → ZMod (p ^ n)) :
    W.M.F := metric_convex_combination α (T.G j E) (T.G (j + 1) E)

structure dense_embedding_data (weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (lam η : ℝ) where
  W : alg_closure_zmod_p_probabilistic_independence_bounds p
  [dense : W.IsDense]
  φ : W.M.tomatroid_structure_entropy_decomposition_determinant_2.Hom weight_bracket_coefficients.M.tomatroid_structure_entropy_decomposition_determinant_2
  log_cubed_bound : ∀ S : W.M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := weight_bracket_coefficients.M) (φ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S
  map_preserves_group_smul : ∀ (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F), finite_strict_complete_distance.cone_maps_to_cone φ log_cubed_bound (g • y) = g • finite_strict_complete_distance.cone_maps_to_cone φ log_cubed_bound y
  cone_maps_eq : ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure → finite_strict_complete_distance.cone_maps_to_cone φ log_cubed_bound (W.F x) = weight_bracket_coefficients.F x
  T : bounded_computable_fn W n lam η
attribute [instance] dense_embedding_data.dense
def dense_embedding_data.map_2 {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (S : dense_embedding_data weight_bracket_coefficients n lam η) (y : S.W.M.F) : weight_bracket_coefficients.M.F := finite_strict_complete_distance.cone_maps_to_cone S.φ S.log_cubed_bound y

end entropy_decomposition_determinant.probabilistic_independence_bounds
