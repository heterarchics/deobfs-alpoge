import Proofs.sieve_data_framework
import Proofs.independent_approximation
import Proofs.weighted_potential_energy
import Proofs.indexed_element_weight_transfer

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties

structure growth_data_sorting_network_permutation_bounds {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (n : ℕ) where
  S : chain_threshold_structure d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  growth_rate_param : ℝ
  bound_value : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def primrec_fst_of_tuple {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function) : τ → integer_valued_function := fun β ω => φ (fun α => Z α ω) β
def flow_update {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def good_element_structure_valuation_integral_closure_convergence {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def projector_pair_structure {A : matroid_structure_entropy_decomposition_determinant_3} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace growth_data_sorting_network_permutation_bounds
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds d n)
def lam : ℝ := K.S.lam
def scaled_lambda (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def good_sequence_condition_witness_weighted_valuation (c : ℕ) (y : A.M.F) : Prop := A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def cubic_dominated_by_u_approximate_embedding_pairing (y : A.M.F) : Prop := matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y K.ρ₀ ∧ d.D y ≤ K.D₁
def approx_condition_D (y : A.M.F) : Prop := A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def lie_algebra_data {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.good_sequence_condition_witness_weighted_valuation c y ∧ multiplicative_homomorphism_structure K.S Z a y e (i * K.π) (c * K.μ)
def weighted_sum_sieve_parameters_and_approximation {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, measure_minkowski_constructions.lift_sum_formula n K.S.κ (fun j => a (α, j)) * z α

structure parameter_constraints_scaled_element_existence : Prop where
  q_lower_bound : 100 ≤ K.Q
  n_positive : 0 < n
  discriminant_n_bound : n ≤ K.Q
  U36_one_plus_U_bound : (K.Q : ℝ) ^ 60 ≤ K.J
  group_order_times_T_power_bound : (K.Q : ℝ) ^ 60 ≤ K.lam
  entropy_bound_function : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  teichmuller_lift_zero_teichmuller_lift_aggregation : 0 ≤ K.S.teichmuller_lift_zero_teichmuller_lift_aggregation ∧ K.S.teichmuller_lift_zero_teichmuller_lift_aggregation * (K.Q : ℝ) ^ 2 ≤ K.scaled_lambda 60
  tr : K.S.transpose_2 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  entropy_bound_m : 2 * K.S.c₀ * (K.S.cubic_rational_function_identity : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.cubic_rational_function_identity ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.data_structure_height_bounds_and_theta_series_approximation ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  sieve_constant : 0 ≤ K.S.sieve_constant ∧ K.S.sieve_constant ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  jacobian_u_bound_exp : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  normalized_squared_norm : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.growth_rate_param) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) ≤ K.π
  span_inclusion : 0 ≤ K.growth_rate_param ∧ 0 ≤ K.S.linear_poly_t ∧ K.growth_rate_param + K.S.linear_poly_t ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.growth_rate_param ≤ K.bound_value ∧ K.bound_value ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.growth_rate_param ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.bound_value + i * K.L ∈ K.S.sizes
  holds_for_small_eta : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def approximation_with_degree_bound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ has_bound_predicate (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.cubic_dominated_by_u_approximate_embedding_pairing y ∧ K.lie_algebra_data Z a y (K.scaled_lambda 60) 100 1 ∧ d.D y ≤ K.weighted_sum_sieve_parameters_and_approximation z a + K.scaled_lambda 60 * K.lam * K.J
structure separation_data {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  indexed_family_indep : realizes_L Z z 0
  tower_one_lower_bound : ∀ δ, K.growth_rate_param ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  val_power_bound : z γ + K.growth_rate_param ≤ z α
  card_fin_m_fintype : K.cubic_dominated_by_u_approximate_embedding_pairing y
  ad_scaling_real_extended : K.lie_algebra_data Z a y (K.scaled_lambda 60) 100 1
  rel_index_multiplicative_formula : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def step_forward_construction : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.separation_data Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.lie_algebra_data (unit_from_truncation Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.scaled_lambda 60)) 98 2) ∧
    K.S.weight_exception_sum_bound K.μ fun q => ∀ m : ℕ, dist ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.scaled_lambda 60
def step_backward_construction : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_valued_function) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.separation_data Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.lie_algebra_data (unit_from_truncation Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.scaled_lambda 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * relation_path_of_length.truncated_log_weighted_sum A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.parameter_constraints_scaled_element_existence
  conjugation_and_level_bound : K.approximation_with_degree_bound
  step : K.step_forward_construction
  con : K.step_backward_construction
end growth_data_sorting_network_permutation_bounds

def size_offset_main_implication_chain_2 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def size_set_main_implication_chain_2 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => size_offset_main_implication_chain_2 J t Q + i * (J / (Q : ℝ) ^ 13))
def extended_object {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : growth_data_sorting_network_permutation_bounds d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  growth_rate_param := t ^ 2
  bound_value := size_offset_main_implication_chain_2 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure main_hypothesis_bundle_derivation_property_equivalence {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : automorphic_data_axioms S b J t
  tower_one_lower_bound : growth_param_conditions n b C S.c₀ J t
  q_lower_bound : 100 ≤ Q
  n_positive : 0 < n
  discriminant_n_bound : n ≤ Q
  t_lower_bound : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = size_set_main_implication_chain_2 J t Q

end bounded_height_framework.E.sieve_parameter_context
