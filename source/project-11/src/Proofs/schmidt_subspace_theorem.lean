import Proofs.twisted_weight_transference
import Proofs.lattice_distance_structure_2
import Proofs.prime_join_defect
import Proofs.siegel_lattice_approximation

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

structure parameter_data_structure {A : adelic_structure} (d : entropy_structure A) (n : ℕ) where
  level : siegel_lemma_data_multivariate_polynomial_homogeneous d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  dist_approx : ℝ
  scale_param_2 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def compose_integer_map {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_field_index) : τ → integer_field_index :=
  fun β ω => φ (fun α => Z α ω) β

def tree_update_map {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ)
    (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0

def valid_tree_structure {B σ : Type} (top bot : B → σ) : Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'

def approximation_existence_diophantine_approximation_construction {A : adelic_structure} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → integer_field_index)
    (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : exists_renaming_subgroup, disagreement_probability_le (apply_function_to_family g Z) (compose_integer_map φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace parameter_data_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (K : parameter_data_structure d n)

def lam_constant : ℝ := K.level.lam

def decaying_lambda (i : ℕ) : ℝ := K.level.lam / (K.Q : ℝ) ^ i

def scaled_J_constant : ℝ := K.J / (K.Q : ℝ) ^ 13

def sqrt_kappa_prime : ℝ := √K.level.κ'

def good_point_scaled (c : ℕ) (y : A.M.F) : Prop :=
  A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (c * K.ρ) ∧ d.D y ≤ c * K.D₀

def base_good_point (y : A.M.F) : Prop := matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y K.ρ₀ ∧ d.D y ≤ K.D₁

def Q_power_good_point (y : A.M.F) : Prop :=
  A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀

def representative_condition {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.good_point_scaled c y ∧ lattice_approximation.divisibility_pair K.level Z a y e (i * K.π) (c * K.μ)

def weighted_sum_decaying_lambda_parameters {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, measure_minkowski_constructions.top_val n K.level.κ (fun j => a (α, j)) * z α

structure parameter_constraints_decaying_lambda_parameters : Prop where
  q_lower_bound : 100 ≤ K.Q
  n_positive : 0 < n
  pair_n_le_m_plus_one : n ≤ K.Q
  U36_one_plus_U_bound : (K.Q : ℝ) ^ 60 ≤ K.J
  lambda_bound_2 : (K.Q : ℝ) ^ 60 ≤ K.lam_constant
  sqrt_three_tau_power_plus_tau_h : K.lam_constant ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.lam_constant ^ 2
  sqrt_scale_product : 0 ≤ K.level.expr_c_sqrt_scale_product ∧ K.level.expr_c_sqrt_scale_product * (K.Q : ℝ) ^ 2 ≤ K.decaying_lambda 60
  trace : K.level.beta_real_definition ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  error_term_def : 2 * K.level.degree_bound_formula_smooth_frame_approximation_height_bounds * (K.level.sum_abs_finset : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.level.sum_abs_finset ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.eval_with_offset ∧
      K.J ≤ K.D₀ ∧
    K.lam_constant ≤ K.ρ
  sieve_constant : 0 ≤ K.level.alpha_real_definition ∧ K.level.alpha_real_definition ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  lemma_nat_inequality : (K.Q : ℝ) ^ 60 * K.μ < K.level.prime_count_in_range.card
  normalized_squared_norm : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.dist_approx) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.homog_poly_degree - K.dist_approx) ≤ K.π
  good_seq_iterated_bound : 0 ≤ K.dist_approx ∧ 0 ≤ K.level.homog_poly_degree ∧ K.dist_approx + K.level.homog_poly_degree ≤ K.J / (K.Q
      : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.dist_approx ≤ K.scale_param_2 ∧ K.scale_param_2 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  selector_in_set : K.dist_approx ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.scale_param_2 + i * K.scaled_J_constant ∈ K.level.sizes
  min_formula : ∀ P ∈ K.level.prime_count_in_range, K.lam_constant ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def existence_of_good_representative : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_field_index) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ locally_approximable_within_error (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 →
    ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
    ∃ y, K.base_good_point y ∧ K.representative_condition Z a y (K.decaying_lambda 60) 100 1 ∧
      d.D y ≤ K.weighted_sum_decaying_lambda_parameters z a + K.decaying_lambda 60 * K.lam_constant * K.J

structure separation_hypothesis {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_field_index) (z : σ → ℝ)
    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) : Prop where
  indexed_family_indep : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z 0
  lam_ge_100 : ∀ δ, K.dist_approx ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  distance_p1X_2L : z γ + K.dist_approx ≤ z α
  card_is_finite : K.base_good_point y
  rep : K.representative_condition Z a y (K.decaying_lambda 60) 100 1
  false_true_indicator_interleave : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)
  sum_le : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28

def forward_iteration_step : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_field_index) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.separation_hypothesis Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J →
      K.representative_condition (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.decaying_lambda 60)) 98 2)
          ∧
    K.level.def_finite_exception_set K.μ fun q => ∀ m : ℕ, dist ((A.pl q).scale_selection ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).scale_selection ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.decaying_lambda 60

def backward_iteration_step : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_field_index) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.separation_hypothesis Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.representative_condition (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s)
        (K.k * (2 * K.decaying_lambda 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * gaussian_prime_sum_bounds.truncated_log_sum A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤
        K.k * d.D y - d.D (h 0) + K.J

structure all_hypotheses_bundle_decaying_lambda_parameters : Prop where
  from_parameter_inequality_bounds_2 : K.parameter_constraints_decaying_lambda_parameters
  predicate_implies_property : K.existence_of_good_representative
  extract_from_structure : K.forward_iteration_step
  property_parameter_inequality_bounds_2 : K.backward_iteration_step

end parameter_data_structure

def size_offset_diophantine_approximation_construction (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def size_set_diophantine_approximation_construction (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => size_offset_diophantine_approximation_construction J t Q + i * (J / (Q : ℝ) ^ 13))

def default_construction {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (b : ℕ) (J t : ℝ) (Q : ℕ)
    :
    parameter_data_structure d n where
  level := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  dist_approx := t ^ 2
  scale_param_2 := size_offset_diophantine_approximation_construction J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122

structure construction_hypothesis {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (b C : ℕ) (J t : ℝ)
    (Q : ℕ) : Prop where
  num : structure_main_hypotheses_multivariate_polynomial_homogeneous S b J t
  lam_ge_100 : growth_conditions n b C S.degree_bound_formula_smooth_frame_approximation_height_bounds J t
  q_lower_bound : 100 ≤ Q
  n_positive : 0 < n
  pair_n_le_m_plus_one : n ≤ Q
  t_lower_bound : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = size_set_diophantine_approximation_construction J t Q

end multivariate_polynomial_homogeneous.scale_params
