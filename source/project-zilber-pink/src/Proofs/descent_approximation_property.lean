import Proofs.descent_approximation

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open W (irreducibility_and_nonzero theta_functoriality integrality_conditions_main embedding_data_automorphic_transfer_framework Int)
def descent_property_prop_descent_approximation_framework : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) p (N X : ℕ), irreducibility_and_nonzero D → irreducibility_and_nonzero D' → theta_functoriality D' D p N X → ∃ j : vec_2 D'.n ℝ → ℂ, D'.smooth_decay_condition j ∧
  (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ D'.tag_of M', ∃ γ ∈ D.tag_of M, matrix_determinant_diophantine_approximation.map_int_to_rat γ * p = p * matrix_determinant_diophantine_approximation.map_int_to_rat γ') → D.symplectic_change_of_basis M w f →
    D'.symplectic_change_of_basis M' (D.n / D'.n * w) fun y => j y ^ w * f (integrality_conditions_main p y)) ∧ ∀ M w r (z : vec_2 D.n ℝ → Fin r → ℂ) Δ M' k f, embedding_data_automorphic_transfer_framework D M w z Δ →
      0 < M' → D'.symplectic_change_of_basis M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (integrality_conditions_main p y)
end almost_complex_lattice_automorphic.descent_approximation_framework
