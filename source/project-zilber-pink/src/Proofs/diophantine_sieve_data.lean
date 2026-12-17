import Proofs.valuation_approximation
import Proofs.diophantine_sieve_defs

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_sieve_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

structure main_construction_data_additive_combinatorics_sieve {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.good_curve_structure c₀
  h_growth_conditions_2 : growth_param_conditions n b C c₀ J t
  ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  good_set_exists : sieve_data_structure_growth_sequence_moments d b C J t (sequence_finset (1 / 2) (inv_sq t) (t ^ b)) ζ
  coproduct_filter_object : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    module_map_teichmuller.approximation_sandwich_bounds.approx_congruence_structure_approximation_sandwich_bounds_3 (inv_sq t) (sequence_finset (1 / 2) (inv_sq t) (t ^ b)) (nat_ceil_pow b t) (ζ' P) (ζ P)

def main_construction_data_additive_combinatorics_sieve.Λ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n) : Finset ℝ := sequence_finset (1 / 2) (inv_sq W.t) (W.t ^ W.b)

def sieve_existence_proposition : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (option_condition : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ⌊W.t ^ (W.b + 5)⌋₊) ∧ height_reduction_structure d W.c₀ W.b W.C W.J W.t (entropy_bound_function W.t W.Λ) W.ζ j z (probabilistic_independence_bounds.shifted_index_map z 0) y option_condition err

def witness_parameter_bounds_prop : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n),
  ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ entropy_bound_function W.t W.Λ ∧ entropy_bound_function W.t W.Λ ≤ module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ∧
  module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * entropy_bound_function W.t W.Λ ∧
  module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ ≤ 2 / 5 * ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2

namespace main_construction_data_additive_combinatorics_sieve
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n)
def floor_t_pow_b_plus_5 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def three_div_sqrt_t : ℝ := 3 / √W.t
def def_sieve_inequality_chain_bounds_2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def def_sieve_inequality_chain_bounds_3 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def def_sieve_inequality_chain_bounds_4 : ℝ := √(2 * n) * inv_sq W.t * (nat_ceil_pow W.b W.t : ℝ)
def weighted_sum_bound_smooth_number_sieve_bounds (k : ℕ) (s : ℝ) : ℝ := inv_sq W.t * (n * entropy_bound_function W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (nat_ceil_pow W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end main_construction_data_additive_combinatorics_sieve

def main_approximation_existence_approximation_framework : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.finite_step_range_condition y ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y W.floor_t_pow_b_plus_5 ∧ d.D y ≤ (1 + W.three_div_sqrt_t) * ((j : ℕ) + 1) * entropy_bound_function W.t W.Λ * z + W.def_sieve_inequality_chain_bounds_2 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * prime_count_in_range W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ prime_finset_from_J W.J, P ∉ B → ∃ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) (fun _ : Unit => probabilistic_independence_bounds.shifted_index_map z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.field_map P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.def_sieve_inequality_chain_bounds_3
def hypothesis_implies_approximation_diophantine_sieve_construction : Prop := sieve_existence_proposition → main_approximation_existence_approximation_framework

def moment_and_weight_bounds : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n),
  (∀ P ∈ prime_finset_from_J W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    minkowski_lower_bound_condition (W.ζ P) (entropy_bound_function W.t W.Λ) α γ a k (W.weighted_sum_bound_smooth_number_sieve_bounds k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.weighted_sum_bound_smooth_number_sieve_bounds k s ∧ W.weighted_sum_bound_smooth_number_sieve_bounds k s ≤ n * ((nat_ceil_pow W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def hypothesis_implies_zeta_bound_diophantine_sieve_construction_2 : Prop := multilinear_sum_bound_prop → moment_and_weight_bounds

def character_sum_properties : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n), ∀ P ∈ prime_finset_from_J W.J,
  minkowski_functional_axioms (W.ζ P) (entropy_bound_function W.t W.Λ) (sum_lo_times W.t W.Λ) (nat_ceil_pow W.b W.t) ∧
  module_map_teichmuller.global_zeta_properties (W.ζ' P) (module_map_teichmuller.energy_sum (inv_sq W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    proper_analytic_action_data (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.def_sieve_inequality_chain_bounds_4 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    proper_analytic_action_data (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def set_extension_property : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (W : main_construction_data_additive_combinatorics_sieve d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : chain_threshold_structure d n, automorphic_data_axioms S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def main_conditional_chain : Prop := prime_set_approximation_property → main_approximation_existence_approximation_framework → moment_and_weight_bounds → character_sum_properties → witness_parameter_bounds_prop → set_extension_property

end bounded_height_framework.E.diophantine_sieve_construction
