import Proofs.integer_valued_process
import Proofs.sieve_approximation_framework
import Proofs.local_approximation
import Proofs.prime_log_partition_bounds
import Proofs.zeta_truncation_bound
import Proofs.quadratic_form_correction
import Proofs.submodule_index_structure

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

structure chain_threshold_structure {A : adelic_structure} (d : entropy_structure A) (n : ℕ) where
  c₀ : ℝ
  hA : d.good_curve_structure c₀
  W : Finset Nat.Primes
  pmin : ℕ
  linear_poly_t : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ linear_poly_t
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  kappa_nonneg : 0 ≤ κ
  teichmuller_lift_zero_teichmuller_lift_aggregation : ℝ
  ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  weighted_sum_is_homomorphism : ∀ P ∈ W, minkowski_functional_axioms (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), proper_analytic_action_data (fun ω α => E α ω) → ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, module_map_teichmuller.compatible_shift_sequences (ζ' P) κ'
  of_target : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    proper_analytic_action_data (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ teichmuller_lift_zero_teichmuller_lift_aggregation * ∑ q, (a q : ℝ)
  threshold_function : ℕ → ℝ → ℝ
  tuple_x : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin → explicit_root_height_bound (ζ P) κ α γ a k (threshold_function k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  sizes_nonneg : ∀ z ∈ sizes, 0 ≤ z
  threshold_natural : ℕ
  hL : ℝ
  false_paired_element_from_galois : ℝ
  eL : ℝ
  threshold_value : ℝ
  lift : ℝ → Fin n → A.M.F
  h_chain_threshold : ∀ z ∈ sizes, ∀ j : Fin n, A.finite_step_range_condition (lift z j) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (lift z j) threshold_natural ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + false_paired_element_from_galois ∧
    ∀ P ∈ W, ∃ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_exp_index z 0) E threshold_value ∧
      dist (A.fiber_map_x P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  quadratic_fourier_condition : ℕ
  data_structure_height_bounds_and_theta_series_approximation : ℝ
  η : ℝ
  one_le : 1 ≤ quadratic_fourier_condition
  h_eta_pos_3 : 0 < η

namespace chain_threshold_structure
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n)

def main_arithmetic_geometry_results (y : A.M.F) : Prop := A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y S.quadratic_fourier_condition ∧ d.D y ≤ S.data_structure_height_bounds_and_theta_series_approximation
def sieve_constant : ℝ := 4 * (S.data_structure_height_bounds_and_theta_series_approximation + S.c₀ * (S.quadratic_fourier_condition : ℝ) ^ 2) / S.η
def sqrt_eight_lambda_eta : ℝ := √(8 * S.quadratic_fourier_condition * S.η)
def entropy_bound_expression (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.linear_poly_t))
def almost_every_def (m : ℝ) (q : Nat.Primes → Prop) : Prop := ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end chain_threshold_structure

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ}
structure automorphic_data_axioms (S : chain_threshold_structure d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  shift_join : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  linear_poly_t : S.linear_poly_t = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  sum_lo_sq_times : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  teichmuller_lift_zero_teichmuller_lift_aggregation : 0 ≤ S.teichmuller_lift_zero_teichmuller_lift_aggregation ∧ S.teichmuller_lift_zero_teichmuller_lift_aggregation ≤ √(2 * n) * S.lam / t ^ 2
  threshold_function : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.threshold_function k s ∧ S.threshold_function k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  threshold_natural : (S.threshold_natural : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  false_paired_element_from_galois : 0 ≤ S.false_paired_element_from_galois ∧ S.false_paired_element_from_galois ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  threshold_value : 0 ≤ S.threshold_value ∧ S.threshold_value ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  quadratic_fourier_condition : S.quadratic_fourier_condition = ⌊J ^ (1 / 4 : ℝ)⌋₊
  data_structure_height_bounds_and_theta_series_approximation : S.data_structure_height_bounds_and_theta_series_approximation = J ^ 3
  η : S.η = J⁻¹ ^ 2
end bounded_height_framework_2.E
