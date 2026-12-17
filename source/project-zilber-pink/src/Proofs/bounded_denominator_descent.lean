import Proofs.descent_approximation

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open W (irreducibility_and_nonzero theta_functoriality)
def bounded_denominator_condition_descent_approximation_framework : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) p (N : ℕ), D.n ≤ n → irreducibility_and_nonzero D → irreducibility_and_nonzero D' → theta_functoriality D' D p N N → |(transpose_relation D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.tag_of (M * q), ∃ γ ∈ D.tag_of (3 * M), matrix_determinant_diophantine_approximation.map_int_to_rat γ * p = p * matrix_determinant_diophantine_approximation.map_int_to_rat γ'
end almost_complex_lattice_automorphic.descent_approximation_framework
