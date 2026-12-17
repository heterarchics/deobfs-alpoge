import Proofs.diophantine_sieve_construction
import Proofs.sieve_inequality_implication
import Proofs.siegel_lemma_data_setup
import Proofs.prime_count_lower_bound

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_sieve_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

structure flat_approximation_data {A : adelic_structure} (d : entropy_structure A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.good_curve_structure c₀
  h_growth_conditions : multivariate_polynomial_homogeneous.growth_conditions n b C c₀ J t
  ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  good_set_exists : good_set_existence d b C J t (sequence_finset (1 / 2) (inv_sq t) (t ^ b)) ζ
  coproduct_filter_object : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    module_map_teichmuller.approximation_sandwich_bounds.approx_congruence_structure_approximation_sandwich_bounds_2 (inv_sq t) (sequence_finset (1 / 2) (inv_sq t) (t ^ b)) (nat_ceil_pow b t) (ζ' P) (ζ P)

def flat_approximation_data.Λ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : flat_approximation_data d n) : Finset ℝ := sequence_finset (1 / 2) (inv_sq W.t) (W.t ^ W.b)

def sieve_existence_proposition : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : flat_approximation_data d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (option_condition : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊W.t ^ (W.b + 5)⌋₊) ∧ height_reduction_structure d W.c₀ W.b W.C W.J W.t (sum_lo_sq_times W.t W.Λ) W.ζ j z (probabilistic_independence_bounds.shifted_exp_index z 0) y option_condition err

def prop_diophantine_sieve_construction : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : flat_approximation_data d n),
  ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ sum_lo_sq_times W.t W.Λ ∧ sum_lo_sq_times W.t W.Λ ≤ module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ∧
  module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * sum_lo_sq_times W.t W.Λ ∧
  module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ≤ 2 / 5 * ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2

namespace flat_approximation_data
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : flat_approximation_data d n)
def floor_t_pow_b_plus_5 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def three_div_sqrt_t : ℝ := 3 / √W.t
def def_sieve_inequality_chain_bounds_2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def def_sieve_inequality_chain_bounds_3 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def def_sieve_inequality_chain_bounds_4 : ℝ := √(2 * n) * inv_sq W.t * (nat_ceil_pow W.b W.t : ℝ)
def error_bound_expression_sieve_inequality_chain_bounds (k : ℕ) (s : ℝ) : ℝ := inv_sq W.t * (n * sum_lo_sq_times W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (nat_ceil_pow W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end flat_approximation_data

def approximation_existence_property_diophantine_sieve_construction_3 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : flat_approximation_data d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y W.floor_t_pow_b_plus_5 ∧ d.D y ≤ (1 + W.three_div_sqrt_t) * ((j : ℕ) + 1) * sum_lo_sq_times W.t W.Λ * z + W.def_sieve_inequality_chain_bounds_2 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * prime_count_in_range W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J, P ∉ B → ∃ E, multivariate_polynomial_homogeneous.approximation_by_modular_encoding ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_exp_index z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.res_functorial_map P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.def_sieve_inequality_chain_bounds_3
def hypothesis_implies_approximation_diophantine_sieve_construction : Prop := sieve_existence_proposition → approximation_existence_property_diophantine_sieve_construction_3

def zeta_bound_and_growth_property : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : flat_approximation_data d n),
  (∀ P ∈ multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    explicit_root_height_bound (W.ζ P) (sum_lo_sq_times W.t W.Λ) α γ a k (W.error_bound_expression_sieve_inequality_chain_bounds k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.error_bound_expression_sieve_inequality_chain_bounds k s ∧ W.error_bound_expression_sieve_inequality_chain_bounds k s ≤ n * ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def hypothesis_implies_zeta_bound_diophantine_sieve_construction_3 : Prop := multivariate_polynomial_homogeneous.main_hypothesis_prop_multivariate_polynomial_homogeneous → zeta_bound_and_growth_property

def zeta_operational_properties : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : flat_approximation_data d n), ∀ P ∈ multivariate_polynomial_homogeneous.primes_in_interval_multivariate_polynomial_homogeneous W.J,
  minkowski_functional_axioms (W.ζ P) (sum_lo_sq_times W.t W.Λ) (sum_lo_times W.t W.Λ) (nat_ceil_pow W.b W.t) ∧
  module_map_teichmuller.global_zeta_properties (W.ζ' P) (module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    uniform_random_variable (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.def_sieve_inequality_chain_bounds_4 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    uniform_random_variable (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def set_construction_property : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : flat_approximation_data d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : multivariate_polynomial_homogeneous.siegel_lemma_data_multivariate_polynomial_homogeneous d n, multivariate_polynomial_homogeneous.structure_main_hypotheses_multivariate_polynomial_homogeneous S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.degree_bound_formula_smooth_frame_approximation_height_bounds = W.c₀ ∧ S.construct_jacket_instance = W.ζ ∧ S.greedy_basis_prop = W.ζ'

def main_property_chain : Prop := multivariate_polynomial_homogeneous.prime_interval_existence_prop → approximation_existence_property_diophantine_sieve_construction_3 → zeta_bound_and_growth_property → zeta_operational_properties → prop_diophantine_sieve_construction → set_construction_property

end bounded_height_framework.E.diophantine_sieve_construction
