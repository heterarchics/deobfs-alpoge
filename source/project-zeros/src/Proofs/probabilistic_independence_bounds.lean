module

public import Proofs.combinatorial_variance_bound
public import Proofs.convolution_measurable_entropy
public import Proofs.zmod_approximation_equidistribution

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

section conjecture_hypothesis_coercions
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
open Classical in
def one_point_weighted_sum_probabilistic_independence_bounds {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  limit_of_frobenius_twists p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0)
    ((s : K) : OnePoint K)
end conjecture_hypothesis_coercions

def degree_triple : Fin 3 → ℕ := ![0, 2, 3]
def epsilon_bound_probabilistic_independence_bounds (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def epsilon_bound_v2 (η l : ℝ) : ℝ≥0 := (hi_expand η l).toNNReal
def epsilon_bound_lo (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def span_scaled_element {m : ℕ} (E₁ E₂ : product_finite_type → ZMod m) (s : ℤ) : product_finite_type → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def metric_convex_combination {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure flat_sequence (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  q : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  f : ℕ → (product_finite_type → ZMod (p ^ n)) → W.M.F
  G_at_zero_vanishes : ∀ E, uniform_random_variable E → G 0 E = 0
  G_satisfies_property : ∀ j ≤ n, eqv_and_measurable_structure (G j)
  h_le_refl : ∀ j ≤ n, Le (G j) (G j)
  g_negation_symmetry : ∀ j ≤ n, ∀ E, uniform_random_variable E → G j (fun ω => -E ω) = G j E
  cocycle_well_defined : ∀ j ≤ n, ∀ E E', uniform_random_variable E → uniform_random_variable E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) →
    G j E = G j E'
  g_monotone_in_gamma_and_level : ∀ j ≤ n, Le (G j) (kernel_quotient_path_construction W)
  norm_moment_bound : ∀ j ≤ n, ∀ E, uniform_random_variable E → norm_from_origin (G j E) ^ 2 = j * log_ratio_expr η ∧ subgaussian_moment_bound (G j E)
  weighted_sum_equivalence : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, eqv_and_measurable_structure fun E => metric_convex_combination α (G j E) (G (j + 1) E)
  tower_eval_le_scaled : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => metric_convex_combination α (G j E) (G (j + 1) E)) (kernel_quotient_path_construction W)
  interpolation_bound_convolution_shift_and_tower_norm_bounds : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, uniform_random_variable E → subgaussian_moment_bound (metric_convex_combination α (G j E) (G (j + 1) E)) ∧
    norm_from_origin (metric_convex_combination α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * log_ratio_expr η ∧
    dist (metric_convex_combination α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * log_ratio_expr η
  h_eqv_measurable : ∀ j < n, eqv_and_measurable_structure (q j)
  q_satisfies_weight_condition : ∀ j < n, Le (q j) fun E => epsilon_bound_v2 η lam • kernel_quotient_path_construction W E
  cocycle_norm_bound : ∀ j < n, ∀ E, uniform_random_variable E → norm_from_origin (q j E) ≤ 2 * lam * √(n + 1)
  transform_G_has_property : ∀ j < n, eqv_and_measurable_structure (f j)
  f_eval_valuation_le_one : ∀ j < n, Le (f j) (kernel_quotient_path_construction W)
  norm_sq_eq_log_p : ∀ j < n, ∀ E, uniform_random_variable E → norm_from_origin (f j E) ^ 2 = Real.log p + j * log_ratio_expr η
  moment_bound : ∀ j < n, ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) → subgaussian_moment_bound (q j E₁ ⊞₂ epsilon_bound_v2 η lam • G j E₂)
  p_div_congruence : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), uniform_random_variable (shifted_pair E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (span_scaled_element E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • G j E₂ = q j (span_scaled_element E₁ E₂ s') ⊞₂ epsilon_bound_v2 η lam • G j E₂
  prime_ge7_tower_bound : ∀ j < n, ∀ (r : (product_finite_type → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) →
    ∀ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ lam.toNNReal • G j E₂
    let u := one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) x 6
    is_nonpositive_on_special_set u ∧ step_indicator_diff_orthogonal_pair_lattice_steps W (epsilon_bound_probabilistic_independence_bounds η lam) u = q j (span_scaled_element E₁ E₂ 6) ⊞₂ epsilon_bound_v2 η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : product_finite_type → Δ) (y : Fin 3 → W.M.F), Indep (shifted_pair E₁ E₂) Z → (∀ v, stabilizer_of_coloring Z (y v)) →
      one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ one_point_weighted_sum_probabilistic_independence_bounds p (fun v => (degree_triple v : ℤ)) y 6
  h_nonpositive_field : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, uniform_random_variable E →
    is_nonpositive_on_special_set (meet_ladder W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (meet_ladder W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤
      lam ^ 2 / ρ
  prob_indep_bound_7 : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', uniform_random_variable (shifted_pair E E') →
    preserves_truncation E (lam.toNNReal • kernel_quotient_path_construction W (span_scaled_element E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  exponential_alpha_bound : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (log_ratio_expr η) / k ≤ α → α ≤ 1 →
    uniform_random_variable (shifted_pair E₁ E₂) →
    let x := fun v : Fin k =>
      epsilon_bound_lo η lam • (metric_convex_combination α (G j (span_scaled_element E₁ E₂ (c v))) (G (j + 1) (span_scaled_element E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * norm_from_origin (x v)) ^ 2 - norm_from_origin (one_point_weighted_sum_probabilistic_independence_bounds p c x s) ^ 2 ≤ 2 * k * lo η lam * (hi_expand η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * epsilon_bound_lo η lam)⁻¹ • one_point_weighted_sum_probabilistic_independence_bounds p c x s)
      (metric_convex_combination (α - 1 / k) (G j (span_scaled_element E₁ E₂ s)) (G (j + 1) (span_scaled_element E₁ E₂ s)) ⊞₂
        metric_convex_combination (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * log_ratio_expr η) / k
  scaled_tower_distance_bound : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → uniform_random_variable (shifted_pair E₁ E₂) →
    dist (one_point_weighted_sum_probabilistic_independence_bounds p c (fun v => q j (span_scaled_element E₁ E₂ (c v)) ⊞₂ epsilon_bound_v2 η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (span_scaled_element E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • G j E₂)) ≤ 7 * lam * √(log_ratio_expr η)

def flat_sequence.apply_martingale_transform {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (T : flat_sequence W n lam η) (j : ℕ) (α : ℝ)
    (E : product_finite_type → ZMod (p ^ n)) : W.M.F := metric_convex_combination α (T.G j E) (T.G (j + 1) E)

structure dense_embedding_data (weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (lam η : ℝ) where
  W : alg_closure_zmod_p_probabilistic_independence_bounds p
  [dense : W.IsDense]
  φ : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom weight_bracket_coefficients.M.tomatroid_structure_entropy_decomposition_determinant_4
  is_pow_of_succ : ∀ S : W.M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := weight_bracket_coefficients.M) (φ.app Unit S) = finite_strict_complete_distance.is_pow_of_succ S
  map_preserves_group_smul : ∀ (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F), finite_strict_complete_distance.lift_filter_from_submodule φ is_pow_of_succ (g • y) = g • finite_strict_complete_distance.lift_filter_from_submodule φ is_pow_of_succ y
  cone_maps_eq : ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → finite_strict_complete_distance.lift_filter_from_submodule φ is_pow_of_succ (W.F x) = weight_bracket_coefficients.F x
  T : flat_sequence W n lam η
attribute [instance] dense_embedding_data.dense
def dense_embedding_data.core_morphism_map {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η : ℝ} (S : dense_embedding_data weight_bracket_coefficients n lam η) (y : S.W.M.F) : weight_bracket_coefficients.M.F :=
  finite_strict_complete_distance.lift_filter_from_submodule S.φ S.is_pow_of_succ y

end entropy_decomposition_determinant.probabilistic_independence_bounds
