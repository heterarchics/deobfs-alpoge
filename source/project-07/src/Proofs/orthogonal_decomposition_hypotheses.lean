module
public import Proofs.gowers_sphere_energy_bounds
public import Proofs.admissible_tangent_vectors
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.Pair
open bounded_height_framework.divisor_bound_lattice_geometry.admissible_tangent_vectors MvPolynomial

def orthogonal_decomposition_set_orthogonal_decomposition (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    squared_norm (primitive_part y) ≤ squared_norm e ∧ squared_norm (primitive_part (z - y)) ≤ squared_norm e}

def pair_determinant_gcd (e Y : Fin 4 → ℤ) : ℤ := Finset.univ.gcd fun p : Fin 4 × Fin 4 => e p.1 * Y p.2 - e p.2 * Y p.1

def divisor_bound_exponent_pair_correlation_hypotheses (ε : ℝ) : ℝ := (1 + 2 / ε) ^ (2 : ℝ) ^ (1 / ε)

def prime_power_epsilon_bounds : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ divisor_bound_exponent_pair_correlation_hypotheses ε * (N : ℝ) ^ ε

def irreducible_decomposition : Prop := ∀ e Y : Fin 4 → ℤ, vector_gcd e = 1 → e ⬝ᵥ Y = 0 → Y ≠ 0 →
  0 < pair_determinant_gcd e Y ∧ ∃ (s : ℤ) (y₁ : Fin 4 → ℤ), Y = s • e + pair_determinant_gcd e Y • y₁ ∧ |s| ≤ pair_determinant_gcd e Y ∧
    ∀ j, |y₁ j| ≤ |Y j| + |e j|

def shifted_gcd_divisibility_hypothesis : Prop := ∀ e z y : Fin 4 → ℤ, vector_gcd e = 1 → y ∈ orthogonal_decomposition_set_orthogonal_decomposition e z →
  0 < pair_determinant_gcd e (z - (2 : ℤ) • y) ∧ pair_determinant_gcd e (z - (2 : ℤ) • y) ∣ squared_norm z

def wedge_product_inequality_hypothesis : Prop := ∀ (e Y u v : Fin 4 → ℤ) (g : ℤ), e ⬝ᵥ Y = 0 → e ⬝ᵥ u = 0 → e ⬝ᵥ v = 0 → Y ⬝ᵥ u = 0 →
  Y ⬝ᵥ v = 0 → (∃ i j, u i * v j ≠ u j * v i) → (∀ i j, pair_determinant_gcd e Y * g ∣ 4 * (u i * v j - u j * v i)) →
    g ^ 2 * squared_norm e * squared_norm Y ≤ 16 * (squared_norm u * squared_norm v - (u ⬝ᵥ v) ^ 2)

def p_adic_divisibility_hypothesis : Prop := ∀ (e e' w₁ w₂ v₁ v₂ : Fin 4 → ℤ) (g c α₁ α₂ β₁ β₂ : ℤ), vector_gcd e = 1 → g ≠ 0 →
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → (α₁ = 0 ∨ padicValInt q g ≤ padicValInt q α₁) ∧
    (α₂ = 0 ∨ padicValInt q g ≤ padicValInt q α₂)) →
  (2 : ℤ) • (α₁ • e' + g • w₁) = β₁ • e + c • v₁ → (2 : ℤ) • (α₂ • e' + g • w₂) = β₂ • e + c • v₂ →
    ∀ i j, c * g ∣ 4 * ((α₁ * e' i + g * w₁ i) * (α₂ * e' j + g * w₂ j) -
      (α₁ * e' j + g * w₁ j) * (α₂ * e' i + g * w₂ i))

def cell_partition_hypothesis_pair_correlation_hypotheses : Prop := ∀ (B : ℕ) (δ : ℝ), 0 < δ → 1 ≤ B → ∃ (N : ℕ) (cell : (Fin 4 → ℤ) → Fin N),
  (N : ℝ) ≤ (Real.logb 2 B + 2) * (8 * Real.exp (δ * Real.log B) + 2) ^ 4 ∧ ∀ y y' : Fin 4 → ℤ, y ≠ 0 → y' ≠ 0 →
    squared_norm y ≤ B → squared_norm y' ≤ B → cell y = cell y' →
      ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ squared_norm y

def variety_count_bound_hypothesis : Prop := ∀ D : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℝ, ∀ (e z : Fin 4 → ℤ) (j₁ j₂ m : Fin 4)
  (G : MvPolynomial (Fin 2) ℚ), z ≠ 0 → e m ≠ 0 → j₁ ≠ j₂ → m ≠ j₁ → m ≠ j₂ → G ≠ 0 → G.totalDegree ≤ D →
    ({y : Fin 4 → ℤ | e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧ eval ![(y j₁ : ℚ), y j₂] G = 0}.ncard : ℝ) ≤
      K * (squared_norm z : ℝ) ^ ε

def separated_set_cardinality_hypothesis : Prop := ∀ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ (e z : Fin 4 → ℤ) (c : ℤ) (S : Finset (Fin 4 → ℤ)),
  vector_gcd e = 1 → squared_norm e ≤ B → squared_norm z ≤ B → (∀ y ∈ S, y ∈ orthogonal_decomposition_set_orthogonal_decomposition e z ∧ pair_determinant_gcd e (z - (2 : ℤ) • y) = c) →
    (∀ y ∈ S, ∀ y' ∈ S, ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ squared_norm y) →
      (S.card : ℝ) ≤ Real.exp (δ * Real.log B)

def content_implication : Prop := irreducible_decomposition → shifted_gcd_divisibility_hypothesis
def main_hypothesis_chain_pair_correlation_hypotheses : Prop := main_existence_statement_admissible_tangent_vectors → variety_count_bound_hypothesis → irreducible_decomposition → wedge_product_inequality_hypothesis → p_adic_divisibility_hypothesis → separated_set_cardinality_hypothesis
def pair_correlation_conclusion : Prop := cell_partition_hypothesis_pair_correlation_hypotheses → prime_power_epsilon_bounds → shifted_gcd_divisibility_hypothesis → separated_set_cardinality_hypothesis → ∃ C : ℝ → ℝ, gowers_sphere_energy_bounds.diophantine_quadruple_condition C

theorem main_pair_correlation_theorem (frames : main_existence_statement_admissible_tangent_vectors) (forall_transfer : variety_count_bound_hypothesis) (divisors : prime_power_epsilon_bounds)
    (decomposition : irreducible_decomposition) (wedge : wedge_product_inequality_hypothesis) (h_padic_div : p_adic_divisibility_hypothesis) (cells : cell_partition_hypothesis_pair_correlation_hypotheses)
    (content : content_implication) (truncated_pattern_sum : main_hypothesis_chain_pair_correlation_hypotheses) (pair : pair_correlation_conclusion) : ∃ C : ℝ → ℝ, gowers_sphere_energy_bounds.diophantine_quadruple_condition C :=
  pair cells divisors (content decomposition) (truncated_pattern_sum frames forall_transfer decomposition wedge h_padic_div)

end bounded_height_framework.divisor_bound_lattice_geometry.Pair
