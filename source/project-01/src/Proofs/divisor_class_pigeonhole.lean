import Proofs.polarization_effective_bound

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField CategoryTheory

def isomorphic_divisor_classes {K : field_structure_def} (A B : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def exists_conjugate_pair (g d n N : ℕ) : Prop := ∀ (K : field_structure_def) [NumberField K] (A : Fin (N + 1) → proper_integral_group_object_galois_stabilizer_arithmetic K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : rule_entry K) (E : padic_data w), n < E.p → ramification_condition_ramification_uniformization (A i) w) → ∃ a b, a ≠ b ∧ isomorphic_divisor_classes (A a) (A b)

def bounded_search_property_matrix_quadratic_forms_2 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, exists_conjugate_pair g n n (B n)

def unbounded_search_property : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, exists_conjugate_pair g d n (B n)

end matrix_quadratic_forms_2
