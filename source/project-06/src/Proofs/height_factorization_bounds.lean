import Proofs.quadratic_aux_polynomial_setup

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

def fractional_ideal_element_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, number_field_height_bound_filtration_height_bounds F * N w ≤ w u ∧ w u ≤ 3 * number_field_height_bound_filtration_height_bounds F * N w

def exists_nonzero_product_with_log_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ bounded_by_height (u * v) (Real.exp (local_height_weight u))

def house_and_log_bound_from_predicate_filtration_height_bounds_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ number_field_height_bound_filtration_height_bounds F * c → bounded_by_height x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * number_field_height_bound_filtration_height_bounds F * c ∧
    Real.log (number_field_height_bound_filtration_height_bounds F * c) ≤ local_height_weight x ∧ local_height_weight x ≤ Real.log (3 * number_field_height_bound_filtration_height_bounds F * c)

def factorization_with_height_control : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ local_height_weight u ≤ local_height_weight U ∧
    log_house U ≤ log_house u + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧ log_house V ≤ log_house u + Real.log (9 * number_field_height_bound_filtration_height_bounds F) ∧
    log_house M ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ∧ local_height_weight M ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2)

def height_inequality_chain : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    height_error_bound (explicit_growth_bound B k) F ≤ J →
    2 ≤ number_field_height_bound_filtration_height_bounds F ∧ 0 < J ∧ height_error_bound (B (degree_bound_sq_filtration_height_bounds k)) F ≤ 2 * J ∧
    (B (degree_bound_sq_filtration_height_bounds k) : ℝ) * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) ≤ J ∧ Real.log (9 * number_field_height_bound_filtration_height_bounds F) ≤ J / 4

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
