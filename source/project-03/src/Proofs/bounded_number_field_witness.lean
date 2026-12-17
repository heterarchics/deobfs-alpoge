import Proofs.computable_lattice_approx

namespace matrix_quadratic_forms

open galois_stabilizer_spec NumberField in
def bounded_number_field_property (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ tree_truncation_data A σ),
    Module.finrank ℚ K ≤ b → dim A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : rule_entry K) (E : padic_data w), n < E.p → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds A w) → schematization_data (U := U) t u → P u.ker

def computable_witness_existence : Prop := ∀ b, ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, bounded_number_field_property b n (lattice_approximation_data (H n) (R n))

def bounded_finite_subgroup_witness : Prop := ∀ b, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ bounded_number_field_property b n fun {g} Λ => ∃ Λ' ∈ S g, isomorphic_lattices Λ Λ'

end matrix_quadratic_forms
