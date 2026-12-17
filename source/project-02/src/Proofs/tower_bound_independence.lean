module
public import Proofs.height_bound_conjecture_5
public import Proofs.height_bound_properties
public import Proofs.multivariable_height_bound

@[expose] public section

namespace bounded_height_framework.height_bound_conjectures.equal_sums_powers_main

open MvPolynomial

def iterate_Q (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => iterate_Q Q j + Q (iterate_Q Q j) * (Q (iterate_Q Q j) + 1)

def tower_bound_height_bound_main_framework (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def bound_d_n_M (m r : ℕ) : ℕ := tower_bound_height_bound_main_framework m r * r

def degree_encoding (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e

def shifted_degree_via_encoding (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (degree_encoding k n s e J) + e

def combined_bound_height_bound_main_framework (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := extended_scaled_binomial N k K + 1
  let J := scaled_binomial_Nk N k
  let Q := fun s => G (degree_encoding k m s e J)
  B e (full_height_bound_expression N k e K (∑ j ∈ Finset.range (k + 1), shifted_degree_via_encoding G k m (iterate_Q Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), bound_d_n_M (k + 1 + m) (Q (iterate_Q Q j))

noncomputable section

open NumberField Height IsDedekindDomain Real Module bounded_height_framework.height_bound_conjectures bounded_height_framework.V.algebraic_independence_bounding

def polynomial_independence_property : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, bounded_height_number_field_structure (iterate_Q Q j) (E b)) ∧ jacobian_nondegeneracy_algebraic_independence_bounding T E ρ ∧
        ∀ H : MvPolynomial T ℤ, bounded_height_number_field_structure (Q (iterate_Q Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0

def bounded_coefficient_finiteness : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, bounded_height_number_field_structure r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, bound_d_n_M (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, bounded_height_number_field_structure r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

def height_bound_property_height_bound_main_framework_2 (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    good_tuple_condition_height_bound_conjectures_2 ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, bounded_height_number_field_structure s (E b)) → jacobian_nondegeneracy_algebraic_independence_bounding T E ρ → ∀ x : Fin n → L, (∀ i, prod_x_minus_elements ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ bounded_height_number_field_structure (G (degree_encoding k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, log_height_of_inverses ρ (x i) ≤ sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ ⋃ i, nonvanishing_set_of_rho ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + sum_log_heights ρ) + log |(discr L : ℝ)| +
          shifted_degree_via_encoding G k n s e J

def V_implies_height_bound : Prop := ∀ G : ℕ → ℕ, bounded_height_framework.V.height_bound_framework_2.height_bound_multivariable G G → height_bound_property_height_bound_main_framework_2 G

def main_bound_conclusion_height_bound_main_framework : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), height_bound_property_height_bound_main_framework_2 G → polynomial_independence_property → bounded_coefficient_finiteness → bounded_height_solution_bound →
    bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main.bounded_height_element_count_height_bound_framework_5 B → uniform_card_bound_property (combined_bound_height_bound_main_framework G B)

end

end bounded_height_framework.height_bound_conjectures.equal_sums_powers_main
