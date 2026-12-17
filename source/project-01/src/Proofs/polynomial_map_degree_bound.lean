import Proofs.prime_variety_dimension

set_option autoImplicit false
noncomputable section
namespace special_subvariety_dynamical_conjectures
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}
def metric_extension_exists (C : ℕ) (P : Set (Fin (N + 1) → k)) : Set (Fin (N + 1) → k) :=
  {x | x ≠ 0 ∧ ∀ A : MvPolynomial (Fin (N + 1)) k, A.totalDegree ≤ C → (∀ y ∈ P, eval y A = 0) → eval x A = 0}
def main_sieve_estimate (D : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := metric_extension_exists D Y = Y ∧ ∀ y ∈ Y, ∀ c : k, c ≠ 0 → c • y ∈ Y
def spans_few_lines (n : ℕ) (P : Set (Fin (N + 1) → k)) : Prop := ∃ x : Fin n → Fin (N + 1) → k, ∀ y ∈ P, ∃ i, ∃ c : k, y = c • x i
def rigid_polynomial_system.bounded_height_number_field_conditions (f : rigid_polynomial_system k N d) (D C : ℕ) : Prop := ∀ Y, main_sieve_estimate D Y →
  is_dense_in (f.card_bound_diophantine_height_inequalities ∩ Y) (metric_extension_exists C (f.card_bound_diophantine_height_inequalities ∩ Y)) ∧ ∀ n, spans_few_lines n (f.card_bound_diophantine_height_inequalities ∩ Y) → spans_few_lines C (f.card_bound_diophantine_height_inequalities ∩ Y)
def exists_degree_bound_all_maps : Prop := ∀ (N d D : ℕ) (f : rigid_polynomial_system ℂ N d), 2 ≤ d → ∃ C, f.bounded_height_number_field_conditions D C
def uniform_degree_bound_with_perturbation : Prop := ∀ (N d D : ℕ) (H : ℝ), 2 ≤ d → ∃ C : ℕ, ∃ ε > (0 : ℝ), ∀ f : rigid_polynomial_system dual_algebraic_closure_Q N d, (∀ i m, conductor_sum ![1, (f.F i).coeff m] ≤ H) →
  f.bounded_height_number_field_conditions D C ∧ ∀ Y, main_sieve_estimate D Y → ∀ η ∈ Set.Ioc 0 ε, ∃ Z, main_sieve_estimate C Z ∧ f.small η ∩ Y ⊆ Z ∧ Z ⊆ Y ∧ is_dense_in (f.small (C * η)) Z
end special_subvariety_dynamical_conjectures
