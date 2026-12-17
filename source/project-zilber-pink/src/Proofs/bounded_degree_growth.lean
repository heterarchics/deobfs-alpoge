import Proofs.homogeneous_variety_dim
import Proofs.subspace_codim_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out)

def prop_diophantine_approximation_bound : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ U y X, D.good_sequence_properties U y → D.product_height U y ≤ D.sd y → transfer_structure_congruence.bounded_rational_submodule U X → transfer_structure_congruence.bounded_rational_submodule (D.minimal_sub_object y) ((X + 2) ^ c)
def main_implication_chain_lie_algebra : Prop := F.gram_matrix_determinant → F.galois_gl_finite_fiber → F.field_descent_valuation → F.axiom_dimension_formula → transfer_structure_congruence.step_2_commutator_property → transfer_structure_congruence.Ab_condition_def → prop_diophantine_approximation_bound
def existence_of_approximation_bounded_dependence_structure : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ, galois_scheme_definitions D.L D.y₀ Γ →
  ∃ (r k : ℕ) (u : vec_2 D.n ℝ → Fin r → ℂ), separated_family_structure D Γ k u ∧ ∀ i, shift_le_out D k fun y => u y i
def conditions_imply_approximation_property : Prop := p_adic_data_structure → series_convergence_and_nonvanishing → existence_of_approximation_bounded_dependence_structure

end almost_complex_lattice_automorphic.derivation_basis_structure
