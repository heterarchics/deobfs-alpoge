module
public import Proofs.nth_power_locus_density

@[expose] public section

namespace bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure

open NumberField Height Real Module Polynomial bounded_height_framework_2.height_bound_conjectures

def squarefree_count_bound_property (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, adjusted_density_condition N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (nth_power_locus N f).encard ≤ B N s d

def height_bound_property_height_bound_main_framework_3 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, main_multivariable_approximation N (k + 2) → bounded_finite_set_property_height_bound_conjectures_2 N k e (S N k e)

def height_bound_with_logarithmic_terms (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, good_tuple_condition_height_bound_conjectures_2 ρ →
    ∀ (x₀ : L) (Y : Finset L), prod_x_minus_elements ρ x₀ ≠ 0 →
      (∀ x ∈ Y, prod_x_minus_elements ρ x ≠ 0 ∧ (∃ z : L, z ^ N * prod_x_minus_elements ρ x₀ = prod_x_minus_elements ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + sum_log_heights ρ + e)) →
      Y.card ≤ B

def uniform_card_bound_property (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, main_multivariable_approximation N (k + 2) → height_bound_with_logarithmic_terms N k e K (U N k e K)

def composite_bound_formula_height_bound_main_framework (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s

def counting_sum_with_upper_bound (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))

end bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure
