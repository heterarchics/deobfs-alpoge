import Proofs.theta_determinant_equiv

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure symmetry_data_matrix_quadratic_forms_2 (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  pair_of_fin2 : (ν → ℤ) × (ν → ℤ)
  h_energy_surjective : ∀ l, ∃ l', map (energy_vector l) = energy_vector l'
  sym_inv_x : ∀ l, ∃ l', map.symm (energy_vector l) = energy_vector l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def symmetry_data_matrix_quadratic_forms_2.interchange_condition (T : symmetry_data_matrix_quadratic_forms_2 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, affine_transform W (T.map a) = A *ᵥ affine_transform Ω a) ∧
    ∀ a, gaussian_lattice_product Ω a = κ * alg_ev_map 1 (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (gaussian_lattice_product W) (T.map a)

end matrix_quadratic_forms
