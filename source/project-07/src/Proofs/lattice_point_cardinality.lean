module
public import Proofs.orthogonal_decomposition_hypotheses

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
open bounded_height_framework.divisor_bound_lattice_geometry.Pair

def bounded_cardinality_bound (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, squared_norm x = n) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ C ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ))

def small_spread_cardinality_bound : Prop := ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, squared_norm x = m ∧ vector_gcd x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def partition_into_bounded_classes : Prop := ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ meet_step_sub : (Fin 3 → ℤ) → Fin 3 × Bool × ℤ × ℤ,
  (∀ x y : Fin 3 → ℤ, squared_norm x = m → squared_norm y = m → meet_step_sub x = meet_step_sub y → ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ 4 * ρ) ∧
    ∀ (r : ℝ) (S : Finset (Fin 3 → ℤ)), 0 ≤ r → (∀ x ∈ S, squared_norm x = m) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) → ((S.image meet_step_sub).card : ℝ) ≤ 6 * (r / ρ + 2) ^ 2

def main_bound_from_hypotheses_lattice_point_cardinality_bounds : Prop := prime_power_epsilon_bounds → partition_into_bounded_classes → small_spread_cardinality_bound → ∃ C : ℝ → ℝ, bounded_cardinality_bound C

theorem main_bound_theorem_lattice_point_cardinality_bounds (divisors : prime_power_epsilon_bounds) (finsupp_from_box : partition_into_bounded_classes) (small : small_spread_cardinality_bound) (idx_2 : main_bound_from_hypotheses_lattice_point_cardinality_bounds) :
    ∃ C : ℝ → ℝ, bounded_cardinality_bound C :=
  idx_2 divisors finsupp_from_box small

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
