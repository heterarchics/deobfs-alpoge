import Proofs.polarization_effective_bound

namespace matrix_quadratic_forms

open galois_stabilizer_spec NumberField CategoryTheory

def isomorphic_divisor_classes {K : intermediate_field_Q_galois_stabilizer_arithmetic} (A B : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def pigeonhole_divisor_classes (g d n N : ℕ) : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : Fin (N + 1) → proper_integral_group_object_galois_stabilizer_arithmetic K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : rule_entry K) (E : padic_data w), n < E.p → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (A i) w) → ∃ a b, a ≠ b ∧ isomorphic_divisor_classes (A a) (A b)

def bounded_search_property_matrix_quadratic_forms_2 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, pigeonhole_divisor_classes g n n (B n)

def unbounded_search_property : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, pigeonhole_divisor_classes g d n (B n)

end matrix_quadratic_forms
