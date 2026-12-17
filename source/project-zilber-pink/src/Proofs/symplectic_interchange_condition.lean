import Proofs.theta_determinant_equiv

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure symmetry_data_matrix_quadratic_forms_2 (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  unit_factor_two : (ν → ℤ) × (ν → ℤ)
  h_energy_surjective : ∀ l, ∃ l', map (energy_vector l) = energy_vector l'
  sym_inv_2 : ∀ l, ∃ l', map.symm (energy_vector l) = energy_vector l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def symmetry_data_matrix_quadratic_forms_2.interchange_condition (T : symmetry_data_matrix_quadratic_forms_2 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, affine_transform W (T.map a) = A *ᵥ affine_transform Ω a) ∧
    ∀ a, section_retraction_structure Ω a = κ * transpose_2 1 (local_contribution_at_prime 2 T.unit_factor_two) (section_retraction_structure W) (T.map a)

end matrix_quadratic_forms
