module
public import Proofs.zmod_approximation_equidistribution

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

structure modular_data_structure where
  q₀ : Nat.Primes
  b : ℕ
  b₀ : ℕ
  b₁ : ℕ
  n : ℕ
  N : ℕ
  b_at_least_one : 1 ≤ b
  b_bound : 2 * b * n ≤ b₁
  sieve_width_bound : b₁ + 2 * b * n + b ≤ b₀
  h_size_bound_2 : 2 * b * n + n + 4 * b ≤ b₀
  X : (k : ℕ) → product_finite_type → ZMod ((q₀ : ℕ) ^ (b + 2 * b * (n - k - 1) + b₀))
  Z : product_finite_type → ZMod ((q₀ : ℕ) ^ b₀)
  R : product_finite_type → ZMod ((q₀ : ℕ) ^ b₁)
  sign_order_encard_bounds : ℕ → product_finite_type → ZMod ((q₀ : ℕ) ^ b₁)
  polynomial_closure : ℕ → product_finite_type → ZMod ((q₀ : ℕ) ^ b₀)
  unit_interval_measure : uniform_random_variable fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (sign_order_encard_bounds j ω, polynomial_closure j ω))

namespace modular_data_structure
variable (L : modular_data_structure)

abbrev u : ℕ := (L.q₀ : ℕ) ^ L.b
abbrev s : ℕ := (L.q₀ : ℕ) ^ (2 * L.b)
abbrev B₀ : ℕ := (L.q₀ : ℕ) ^ L.b₀
abbrev M (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * (L.n - k) + L.b₀)
abbrev modulus_exponent_shifted (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)

def recursive_lift_sequence : ℕ → product_finite_type → ℤ
  | 0 => lift_vec_to_O L.Z
  | j + 1 => fun ω => (((lift_vec_to_O (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * recursive_lift_sequence j ω : ℤ) :
      ZMod (L.M (L.n - (j + 1)))).val : ℤ)

def lambda_at_least_100 (k : ℕ) : product_finite_type → ℤ := L.recursive_lift_sequence (L.n - k)

def generic_lift_sequence (top : product_finite_type → ℤ) : ℕ → product_finite_type → ℤ
  | 0 => top
  | j + 1 => fun ω => (((lift_vec_to_O (L.X (L.n - (j + 1))) ω + (L.q₀ : ℤ) * generic_lift_sequence top j ω : ℤ) :
      ZMod (L.modulus_exponent_shifted (L.n - (j + 1)))).val : ℤ)

def small (top : product_finite_type → ℤ) (k : ℕ) : product_finite_type → ℤ := L.generic_lift_sequence top (L.n - k)

def conditional_generator (k j : ℕ) : product_finite_type → ℤ := if j < k then lift_vec_to_O (L.X j) else L.lambda_at_least_100 j

def scaled_R_element (c : ℤ) : product_finite_type → ℤ := fun ω => c * lift_vec_to_O L.R ω

def piecewise_lift_or_scaled (c : ℤ) (k j : ℕ) : product_finite_type → ℤ :=
  if j < k then lift_vec_to_O (L.X j) else if j = L.n then lift_vec_to_O L.R else L.small (L.scaled_R_element c) j

end modular_data_structure
end additive_combinatorics_sieve
