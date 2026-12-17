module
public import Proofs.height_valuation_conjectures
public import Proofs.homogeneous_poly_construction
public import Proofs.height_bound_finiteness
public import Proofs.bounded_log_height

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def ultrafilter_prime_ideal_existence : Prop :=
  ∀ (m : ℕ) (L : ℕ → Type) [∀ j, Field (L j)] [∀ j, CharZero (L j)] (ρ : ∀ j, Fin m → L j) (U : Ultrafilter ℕ),
    ∃ P₀ : Ideal (MvPolynomial (Fin m) ℚ), P₀.IsPrime ∧ (∀ G, G ∈ P₀ ↔ ∀ᶠ j in U, aeval (ρ j) G = 0) ∧
      ∀ᶠ j in U, ∀ G ∈ P₀, aeval (ρ j) G = 0

def linear_multivariate_polynomial : Prop :=
  ∀ (k n : ℕ) (P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ)) (q : MvPolynomial (Fin (k + n + 1)) ℚ), P₀.IsPrime →
    q ∉ Ideal.map (rename (fin_incl_low (n := n))) P₀ →
    ∃ (G₀ : MvPolynomial (Fin (k + 1)) ℚ) (D : ℕ), G₀ ∉ P₀ ∧
      ∀ (L : Type) [Field L] [CharZero L] (ρ : Fin (k + 1) → L), (∀ G ∈ P₀, aeval ρ G = 0) → aeval ρ G₀ ≠ 0 →
        ∀ Z : Finset L, D < Z.card → ∃ x : Fin n → L, (∀ i, x i ∈ Z) ∧ aeval (fin_sum_couple ρ x) q ≠ 0

def height_bound_with_error_term_height_bound_conjectures_2 : Prop :=
  ∀ (N k e : ℕ) (κ : ℝ), main_multivariable_approximation N (k + 2) → ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, good_tuple_condition_height_bound_conjectures_2 ρ →
      ∀ (x₀ : L) (x : Fin (n + 1) → L), prod_x_minus_elements ρ x₀ ≠ 0 →
        (∀ i, prod_x_minus_elements ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * prod_x_minus_elements ρ x₀ = prod_x_minus_elements ρ (x i)) ∧
          logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
          log |(discr L : ℝ)| ≤ κ * (logHeight₁ (x i) + sum_log_heights ρ + e)) →
        ∑ i, log_height_of_inverses ρ (x i) ≤ sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ ⋃ i, nonvanishing_set_of_rho ρ (x i)) +
          ε * logHeight (fin_sum_couple ρ x) + log |(discr L : ℝ)| + e * C →
        logHeight₁ (x 0) ≤ C'

def inner_product_norm : Prop :=
  height_one_bound_conjecture → cardinality_bound_conjecture_height_bound_conjectures_2 → bounded_height_growth_condition → bounded_height_framework.V.main_estimates_and_descent.height_sum_bound_height_bounds_valuations →
    bounded_height_framework.height_valuation_decomposition.finite_nonzero_valuations → height_bound_with_error_term_height_bound_conjectures_2

def conjectures_imply_height_bound_v2 : Prop :=
  zassenhaus_height_bound_statement → ultrafilter_prime_ideal_existence → linear_multivariate_polynomial → height_bound_with_error_term_height_bound_conjectures_2 → bounded_height_framework.height_conjectures_and_cross_ratio.bounded_log_height_finite →
    ∀ (N k e : ℕ) (κ : ℝ), main_multivariable_approximation N (k + 2) → bounded_set_with_height_condition N k e κ

end bounded_height_framework.height_bound_conjectures
