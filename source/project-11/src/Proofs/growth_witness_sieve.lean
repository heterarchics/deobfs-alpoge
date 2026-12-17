import Proofs.sandwich_approximation_bounds
import Proofs.shifted_submodule_measure
import Proofs.local_approximation
import Proofs.quadratic_form_correction

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

structure growth_conditions (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  log2_le_level : Real.log J ≤ t
  j_lower_bound_2 : 20 ≤ J
  b_lower_bound : 20 ≤ b
  growth_bound : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  growth_bound_2 : t ^ C ≤ J
  h_growth_bound_4 : t ^ (10 * (b + 30)) ≤ J

structure witness_data_multivariate_polynomial_homogeneous {A : adelic_structure} (d : entropy_structure A) (n : ℕ) where
  witness_degree : ℕ
  nat_degree : ℕ
  degree_bound_formula_smooth_frame_approximation_height_bounds : ℝ
  scale : ℝ
  height_basic_properties_hold : d.good_curve_structure degree_bound_formula_smooth_frame_approximation_height_bounds
  cubic_growth_dominance : growth_conditions n witness_degree nat_degree degree_bound_formula_smooth_frame_approximation_height_bounds scale (Real.log scale)
  construct_jacket_instance : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  greedy_basis_prop : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  good_set_exists : good_set_existence d witness_degree nat_degree scale
    (sequence_finset (1 / 2) (inv_sq scale) (Real.log scale ^ witness_degree)) construct_jacket_instance
  coproduct_filter_object : ∀ P : Nat.Primes, scale ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * scale ^ 10 →
    module_map_teichmuller.approximation_sandwich_bounds.approx_congruence_structure_approximation_sandwich_bounds_2 (inv_sq scale)
      (sequence_finset (1 / 2) (inv_sq scale) (Real.log scale ^ witness_degree))
      (nat_ceil_pow witness_degree scale) (greedy_basis_prop P) (construct_jacket_instance P)

namespace witness_data_multivariate_polynomial_homogeneous
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ}

def witness_log_scale (W : witness_data_multivariate_polynomial_homogeneous d n) : ℝ := Real.log W.scale

def witness_sieve_set_construction (W : witness_data_multivariate_polynomial_homogeneous d n) : Finset ℝ :=
  sequence_finset (1 / 2) (inv_sq W.scale) (Real.log W.scale ^ W.witness_degree)

end witness_data_multivariate_polynomial_homogeneous

def threshold_10_pow_30 : ℝ := 10 ^ 30

def large_scale_filter {A : adelic_structure} (d : entropy_structure A) (n : ℕ) : Filter (witness_data_multivariate_polynomial_homogeneous d n) :=
  Filter.principal {W | threshold_10_pow_30 ≤ W.witness_log_scale}

class bounded_by_power_multivariate_polynomial_homogeneous (Q x : ℝ) (w : outParam ℤ) : Prop where
  abs_le : |x| ≤ Q ^ w

def primes_in_interval_multivariate_polynomial_homogeneous (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace witness_data_multivariate_polynomial_homogeneous
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : witness_data_multivariate_polynomial_homogeneous d n)

def witness_exponent_floor : ℕ := ⌊W.witness_log_scale ^ (W.witness_degree + 5)⌋₊

def witness_reciprocal_log : ℝ := 3 / √W.witness_log_scale

def expr_a_scale_weighted_power_sum : ℝ :=
  2 * W.witness_log_scale ^ 2 * (W.witness_log_scale ^ (W.witness_degree + W.nat_degree) +
    2 * W.degree_bound_formula_smooth_frame_approximation_height_bounds * W.witness_log_scale ^ (2 * W.witness_degree + 10))

def expr_b_scale_weighted_power_sum : ℝ := 2 * W.witness_log_scale ^ 2 * (3 + 2 * W.witness_log_scale ^ (W.witness_degree - 5))

def expr_c_sqrt_scale_product : ℝ := √(2 * n) * inv_sq W.scale * (nat_ceil_pow W.witness_degree W.scale : ℝ)

def expr_d_parameterized_by_k_and_s (k : ℕ) (s : ℝ) : ℝ := inv_sq W.scale * (n * sum_lo_sq_times W.scale W.witness_sieve_set_construction) +
  2 * n * k * (2 + 2 * n + n * s) * (W.witness_sieve_set_construction.card + 1) ^ 2 *
    (nat_ceil_pow W.witness_degree W.scale : ℝ) ^ 2 / ⌈W.scale ^ 10⌉₊

end witness_data_multivariate_polynomial_homogeneous

end multivariate_polynomial_homogeneous
