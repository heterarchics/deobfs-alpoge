import Proofs.gaussian_measure_approximation_2
import Proofs.growth_witness_sieve
import Proofs.local_approximation
import Proofs.prime_log_partition_bounds
import Proofs.zeta_truncation_bound
import Proofs.quadratic_form_correction
import Proofs.submodule_index_structure

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

structure siegel_lemma_data_multivariate_polynomial_homogeneous {A : adelic_structure} (d : entropy_structure A) (n : ℕ) where
  degree_bound_formula_smooth_frame_approximation_height_bounds : ℝ
  height_basic_properties_hold : d.good_curve_structure degree_bound_formula_smooth_frame_approximation_height_bounds
  prime_count_in_range : Finset Nat.Primes
  s_bound : ℕ
  homog_poly_degree : ℝ
  prime_factor_log_bound : ∀ P ∈ prime_count_in_range, s_bound ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ homog_poly_degree
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  kappa_nonneg : 0 ≤ κ
  expr_c_sqrt_scale_product : ℝ
  construct_jacket_instance : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  greedy_basis_prop : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  minkowski_axiom : ∀ P ∈ prime_count_in_range, minkowski_functional_axioms (construct_jacket_instance P) κ κ₁ lam
  prime_factor_prop : ∀ P ∈ prime_count_in_range, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    uniform_random_variable (fun ω α => E α ω) → construct_jacket_instance P (fun α ω => β α * E α ω) a = construct_jacket_instance P E a
  isExact : ∀ P ∈ prime_count_in_range, module_map_teichmuller.global_zeta_properties (greedy_basis_prop P) κ'
  prime_factor_property : ∀ P ∈ prime_count_in_range, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    uniform_random_variable (fun ω α => E α ω) → dist (greedy_basis_prop P E a) (construct_jacket_instance P E a) ≤ expr_c_sqrt_scale_product * ∑ q, (a q : ℝ)
  expr_d_parameterized_by_k_and_s : ℕ → ℝ → ℝ
  root_height_bound_exists_root_height_bound_homogenization_3 : ∀ P ∈ prime_count_in_range, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ s_bound → explicit_root_height_bound (construct_jacket_instance P) κ α γ a k (expr_d_parameterized_by_k_and_s k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  sizes_nonneg : ∀ z ∈ sizes, 0 ≤ z
  witness_exponent_floor : ℕ
  witness_reciprocal_log : ℝ
  expr_a_scale_weighted_power_sum : ℝ
  expr_b_scale_weighted_power_sum : ℝ
  s_bound_2 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.finite_step_range_condition (lift z j) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (lift z j) witness_exponent_floor ∧
    d.D (lift z j) ≤ (1 + witness_reciprocal_log) * ((j : ℕ) + 1) * κ * z + expr_a_scale_weighted_power_sum ∧
    ∀ P ∈ prime_count_in_range, ∃ E, approximation_by_modular_encoding ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_exp_index z 0) E s_bound_2 ∧
      dist (A.res_functorial_map P (lift z j)) (construct_jacket_instance P E (Pi.single ((), j) 1)) ≤ expr_b_scale_weighted_power_sum
  sum_abs_finset : ℕ
  eval_with_offset : ℝ
  η : ℝ
  sum_abs_ge_one : 1 ≤ sum_abs_finset
  h_eta_pos_3 : 0 < η

namespace siegel_lemma_data_multivariate_polynomial_homogeneous
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n)

def is_meet_generated (y : A.M.F) : Prop := A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y S.sum_abs_finset ∧ d.D y ≤ S.eval_with_offset

def alpha_real_definition : ℝ := 4 * (S.eval_with_offset + S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2) / S.η

def beta_real_definition : ℝ := √(8 * S.sum_abs_finset * S.η)

def def_lambda_bound (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.homog_poly_degree))

def def_finite_exception_set (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.prime_count_in_range, P ∉ B → q P

end siegel_lemma_data_multivariate_polynomial_homogeneous

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ}

structure structure_main_hypotheses_multivariate_polynomial_homogeneous (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (b : ℕ) (J t : ℝ) : Prop where
  j_pow_div_le_card : J ^ 9 / 2 ≤ S.prime_count_in_range.card
  prime_factor_bound : ∀ P ∈ S.prime_count_in_range, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  s_bound : J ^ 10 ≤ S.s_bound
  homog_poly_degree : S.homog_poly_degree = 11 * t
  degree_bound_formula_smooth_frame_approximation_height_bounds : S.degree_bound_formula_smooth_frame_approximation_height_bounds ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  sqrt_three_tau_power_plus_tau_h : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  expr_c_sqrt_scale_product : 0 ≤ S.expr_c_sqrt_scale_product ∧ S.expr_c_sqrt_scale_product ≤ √(2 * n) * S.lam / t ^ 2
  expr_d_parameterized_by_k_and_s : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.expr_d_parameterized_by_k_and_s k s ∧ S.expr_d_parameterized_by_k_and_s k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  witness_exponent_floor : (S.witness_exponent_floor : ℝ) ≤ t ^ (b + 5)
  witness_reciprocal_log : S.witness_reciprocal_log = 3 / √(t)
  expr_a_scale_weighted_power_sum : 0 ≤ S.expr_a_scale_weighted_power_sum ∧ S.expr_a_scale_weighted_power_sum ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  expr_b_scale_weighted_power_sum : S.expr_b_scale_weighted_power_sum ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  s_bound_2 : 0 ≤ S.s_bound_2 ∧ S.s_bound_2 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  sum_abs_finset : S.sum_abs_finset = ⌊J ^ (1 / 4 : ℝ)⌋₊
  eval_with_offset : S.eval_with_offset = J ^ 3
  η : S.η = J⁻¹ ^ 2

end multivariate_polynomial_homogeneous
