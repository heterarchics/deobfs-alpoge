module
public import Proofs.nth_power_locus_density
public import Proofs.log_height_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures

open NumberField Height IsDedekindDomain Real Module bounded_height_framework.height_valuation_decomposition

def height_one_bound_conjecture : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), good_tuple_condition_height_bound_conjectures_2 ρ → prod_x_minus_elements ρ x ≠ 0 →
    logHeight₁ x ≤ log_height_of_inverses ρ x + finrank ℚ L * log 2 ∧
      sum_log_heights ρ ≤ 3 * (k + 1) * (log_height_of_inverses ρ x + finrank ℚ L * log 2)

def local_valuation_inequality_conjecture : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), good_tuple_condition_height_bound_conjectures_2 ρ → prod_x_minus_elements ρ x ≠ 0 → prod_x_minus_elements ρ x₀ ≠ 0 →
    z ^ N * prod_x_minus_elements ρ x₀ = prod_x_minus_elements ρ x → v ∉ separating_valuations_height_bound_conjectures_2 ρ → v ∉ nonvanishing_set_of_rho ρ x₀ → v ∈ nonvanishing_set_of_rho ρ x →
    ∀ m : ℤ, (∀ a, m ≤ neg_log_valuation v (x - cons_zero_extend ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        neg_log_valuation v (vandermonde_like_product ρ x) - ((k + 3).choose 2 : ℤ) * m

def sum_valuation_bound_conjecture : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), good_tuple_condition_height_bound_conjectures_2 ρ → prod_x_minus_elements ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ neg_log_valuation v (x - cons_zero_extend ρ a)⁻¹) →
      (w v : ℤ) ≤ neg_log_valuation v (vandermonde_like_product ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * local_height_weight v ≤
      ((k + 3).choose 2 : ℝ) * log_height_of_inverses ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def cardinality_bound_conjecture_height_bound_conjectures_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), good_tuple_condition_height_bound_conjectures_2 ρ →
    prod_x_minus_elements ρ x ≠ 0 → prod_x_minus_elements ρ x₀ ≠ 0 → z ^ N * prod_x_minus_elements ρ x₀ = prod_x_minus_elements ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * sum_of_weights_over_set (nonvanishing_set_of_rho ρ x \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * log_height_of_inverses ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def main_conjecture_composite : Prop := local_valuation_inequality_conjecture → sum_valuation_bound_conjecture → cardinality_bound_conjecture_height_bound_conjectures_2

def support_cardinality_bound_conjecture : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), sum_of_weights_over_set {v : HeightOneSpectrum (𝓞 L) | neg_log_valuation v y ≠ 0} ≤
    2 * logHeight₁ y

def secondary_composite_conjecture : Prop := positive_part_log_height_bound → negative_part_log_height_bound → finite_nonzero_valuations → support_cardinality_bound_conjecture

def bounded_height_growth_condition : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), good_tuple_condition_height_bound_conjectures_2 ρ →
    prod_x_minus_elements ρ x ≠ 0 → prod_x_minus_elements ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀) ≤ c * (log_height_of_inverses ρ x + finrank ℚ L)

def main_hypothesis_bundle_height_bound_conjectures_2 : Prop := height_one_bound_conjecture → support_cardinality_bound_conjecture → finite_nonzero_valuations → bounded_height_growth_condition

end bounded_height_framework.height_bound_conjectures
