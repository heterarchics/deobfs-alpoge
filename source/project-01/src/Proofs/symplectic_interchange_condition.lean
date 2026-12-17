import Proofs.theta_determinant_equiv

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure symmetry_data_matrix_quadratic_forms_2 (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  pair_of_fin2 : (ν → ℤ) × (ν → ℤ)
  h_energy_surjective : ∀ l, ∃ l', map (lattice_span l) = lattice_span l'
  sym_inv_2 : ∀ l, ∃ l', map.symm (lattice_span l) = lattice_span l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def symmetry_data_matrix_quadratic_forms_2.interchange_condition (T : symmetry_data_matrix_quadratic_forms_2 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, affine_transform W (T.map a) = A *ᵥ affine_transform Ω a) ∧
    ∀ a, relation_data_fast_growing_bounds_algebraic Ω a = κ * sqrt_eight_lambda_eta 1 (main_result_degree_four 2 T.pair_of_fin2) (relation_data_fast_growing_bounds_algebraic W) (T.map a)

end matrix_quadratic_forms_2
