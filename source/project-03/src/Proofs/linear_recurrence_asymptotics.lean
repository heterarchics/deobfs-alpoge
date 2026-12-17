import Proofs.linear_recurrence_height_bound
import Proofs.iterated_sequence_decidability

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

def bounded_nonzero_poly_sequence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  satisfies_linear_recurrence a u ∧ (characteristic_polynomial_height_and_lattice_definitions a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def linear_recurrence_representation (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = weighted_polynomial_eval_sum β Q m

def valid_initial_segment (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (characteristic_polynomial_height_and_lattice_definitions fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def max_abs_char_root {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def dominant_roots_indices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = max_abs_char_root β

def dominant_term_real_part {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominant_roots_indices β, (Q i).eval (x : ℂ) * β i ^ m).re

def max_polynomial_degree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominant_roots_indices β).sup fun i => (Q i).natDegree

def leading_coeff_dominant_sum {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominant_roots_indices β, (Q i).coeff (max_polynomial_degree β Q) * β i ^ m).re

def total_degree_plus_one {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominant_roots_indices β, ((Q i).natDegree + 1)

def eventually_nonneg_dominant {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominant_term_real_part β Q x m

def some_negative_dominant {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, leading_coeff_dominant_sum β Q m < 0

def c_special_form (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominant_term_real_part β Q x m =
      max_abs_char_root β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def good_case {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  eventually_nonneg_dominant β Q ∨ some_negative_dominant β Q ∨ total_degree_plus_one β Q ≤ 5 ∨ total_degree_plus_one β Q = 7 ∨
    (total_degree_plus_one β Q = 6 ∧ ¬c_special_form 7 β Q)

def property_holds_for_all_representations (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < double_factorial_bound_height_and_lattice_definitions k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q → 0 < s → P s β Q

def existence_of_binet_representation : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q

def degree_sum_bound_exponential_and_computability_lemmas : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

def positive_diagonal_quadratic_form (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (double_factorial_bound_height_and_lattice_definitions k * m + r) : ℝ) * dominant_term_real_part β Q m m

def exists_computable_positive_bound : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ positive_diagonal_quadratic_form N

def eventual_nonnegativity (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      eventually_nonneg_dominant β Q → ∀ m, N k H ≤ m → 0 ≤ u (double_factorial_bound_height_and_lattice_definitions k * m + r)

def bounded_negativity_witness (N W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      some_negative_dominant β Q → ∀ M, N k H ≤ M →
        ∃ m, M ≤ m ∧ m < M + W k H ∧ u (double_factorial_bound_height_and_lattice_definitions k * m + r) < 0

def degree_exclusion : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      0 < s → ¬eventually_nonneg_dominant β Q → ¬some_negative_dominant β Q →
        6 ≤ total_degree_plus_one β Q ∧ total_degree_plus_one β Q ≠ 7

def degree_six_negativity (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      total_degree_plus_one β Q = 6 → ¬c_special_form 7 β Q → ¬eventually_nonneg_dominant β Q →
        (∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (double_factorial_bound_height_and_lattice_definitions k * m + r) < 0) ∧
          ∀ M, ∃ m, M ≤ m ∧ u (double_factorial_bound_height_and_lattice_definitions k * m + r) < 0

def dichotomy_property (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (double_factorial_bound_height_and_lattice_definitions k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (double_factorial_bound_height_and_lattice_definitions k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (double_factorial_bound_height_and_lattice_definitions k * m + r) < 0)

def computable_dichotomy (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ dichotomy_property P N N'

def computable_global_nonnegativity_test (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, valid_initial_segment a init →
    property_holds_for_all_representations P a.length (iterate_head_value a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ iterate_head_value a init m)

def computable_eventual_nonnegativity_test (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, valid_initial_segment a init →
    property_holds_for_all_representations P a.length (iterate_head_value a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ iterate_head_value a init m)

def computable_sign_or_combined : Prop :=
  computable_dichotomy (fun _ β Q => eventually_nonneg_dominant β Q ∨ some_negative_dominant β Q) ∧
    computable_global_nonnegativity_test (fun _ β Q => eventually_nonneg_dominant β Q ∨ some_negative_dominant β Q) ∧
      computable_eventual_nonnegativity_test (fun _ β Q => eventually_nonneg_dominant β Q ∨ some_negative_dominant β Q)

def computable_zero_rank_tests : Prop :=
  computable_global_nonnegativity_test (fun _ β Q => max_polynomial_degree β Q = 0) ∧
    computable_eventual_nonnegativity_test (fun _ β Q => max_polynomial_degree β Q = 0)

def computable_property_tests : Prop :=
  computable_dichotomy (fun _ β Q => good_case β Q) ∧
    computable_global_nonnegativity_test (fun _ β Q => good_case β Q) ∧
      computable_eventual_nonnegativity_test (fun _ β Q => good_case β Q)

def computable_tests_bounded_length : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, valid_initial_segment a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ iterate_head_value a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ iterate_head_value a init m)

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
