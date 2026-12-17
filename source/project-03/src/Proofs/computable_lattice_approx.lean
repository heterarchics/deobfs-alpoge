import Proofs.polarization_effective_bound
import Proofs.theta_series_height_bound

namespace matrix_quadratic_forms

open Matrix

def lattice_approximation_data {g : ℕ} (H : ℕ) (R : List (List ℤ)) (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ torsion_subgroup_M Ω) ∧
    (∀ z ∈ torsion_subgroup_M Ω, H.factorial • N *ᵥ z ∈ Λ) ∧ bounded_height_representation_matrix_quadratic_forms H Ω ∧ linear_relation_condition R Ω

def computable_lattice_approximation : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, bounded_dim_predicate n (lattice_approximation_data (H n) (R n))

def conditional_main_result_matrix_quadratic_forms : Prop := elimination_height_bounds.exists_computable_pair_relation_with_computability → computable_lattice_approximation ∧ computable_finite_classification

end matrix_quadratic_forms
