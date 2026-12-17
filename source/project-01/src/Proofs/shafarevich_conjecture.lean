import Proofs.matrix_quadratic_forms_height

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec CategoryTheory

variable {K : field_structure_def} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K}

def injective_compatible_morphism (φ : main_structure_unitary_approximation_setup B →+ main_structure_unitary_approximation_setup A) : Prop :=
  Function.Injective φ ∧ ∃ f : B.X ⟶ A.X, ∀ Q, (φ Q).hom = Q.hom ≫ f

def non_membership_condition (P : valuation_ring_structure A (RingHom.id K)) : Prop := ∀ (B : proper_integral_group_object_galois_stabilizer_arithmetic K) (φ : main_structure_unitary_approximation_setup B →+ main_structure_unitary_approximation_setup A) (n : ℕ),
  injective_compatible_morphism φ → dim B < dim A → n ≠ 0 → valuation_ring_structure.map A (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) rfl (n • P) ∉ φ.range

def is_simple_abelian_variety (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop := ∀ (B : proper_integral_group_object_galois_stabilizer_arithmetic K) (φ : main_structure_unitary_approximation_setup B →+ main_structure_unitary_approximation_setup A), injective_compatible_morphism φ → dim B < dim A → dim B = 0

def main_conjecture_statement_matrix_quadratic_forms_5 : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (P : valuation_ring_structure A (RingHom.id K)),
  (non_membership_condition P → ample_line_bundle P) ∧ (is_simple_abelian_variety A → ¬ IsOfFinAddOrder P → non_membership_condition P)

def shafarevich_conjecture_statement : Prop := (∀ g ≠ 0, ∃ N, valid_parameters_condition g N) ∧ ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K)
  (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ), ∃ k, ∀ N ≠ 0, 16 ∣ N → ∃ m, Nonempty (abelian_variety_structure_matrix_quadratic_forms A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) (dim A) k N m)

end matrix_quadratic_forms_2
