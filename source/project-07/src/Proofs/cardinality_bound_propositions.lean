module
public import Proofs.lattice_point_cardinality

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open bounded_height_framework.divisor_bound_lattice_geometry.Pair

def small_set_cardinality_bound (m₀ : ℝ → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ m ≥ m₀ δ, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, squared_norm x = m ∧ vector_gcd x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def threshold_function_definition (m₀ : ℝ → ℕ) (ε : ℝ) : ℝ := 204 * divisor_bound_exponent_pair_correlation_hypotheses (ε / 8) * (2 * m₀ (ε / 8) + 1) ^ 3

def general_cardinality_bound (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, squared_norm x = m) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (1 + r ^ 2 / √(m : ℝ))

def main_implication_proposition_lattice_point_cardinality_bounds : Prop := prime_power_epsilon_bounds → partition_into_bounded_classes → ∀ m₀, small_set_cardinality_bound m₀ → bounded_cardinality_bound (threshold_function_definition m₀)

def second_implication_proposition : Prop := ∀ m₀, bounded_cardinality_bound (threshold_function_definition m₀) → general_cardinality_bound fun n => ⌈threshold_function_definition m₀ (1 / (n + 1))⌉₊

theorem final_bound_theorem (divisors : prime_power_epsilon_bounds) (finsupp_from_box : partition_into_bounded_classes) (m₀ : ℝ → ℕ) (small : small_set_cardinality_bound m₀)
    (eleven_fold_iterate_satisfies_approximation : main_implication_proposition_lattice_point_cardinality_bounds) (valuation_divisibility_criterion_valuation_membership_derivation : second_implication_proposition) : general_cardinality_bound fun n => ⌈threshold_function_definition m₀ (1 / (n + 1))⌉₊ :=
  valuation_divisibility_criterion_valuation_membership_derivation m₀ (eleven_fold_iterate_satisfies_approximation divisors finsupp_from_box m₀ small)

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
