import Proofs.homogeneous_variety_dim
import Proofs.subspace_codim_action
import Proofs.exponential_decay_covering

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out)

def cross_domain_galois_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) Γ (M : ℕ), 0 < M → D.tag_of M ≤ Γ → Γ ≤ D.tag_of 1 → ∃ (r k : ℕ) (u : vec_2 D.n ℝ → Fin r → ℂ),
  separated_family_structure D Γ k u ∧ (∀ i, shift_le_out D k fun y => u y i) ∧ ∀ y, D.matrix_entrywise_bounded_analytic y → ∀ i j, IsAlgebraic ℚ (u y i / u y j)
def goal_d : Prop := p_adic_data_structure → matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → H.exponential_decay_bound_transcendence_main_hypotheses → F.product_ideal_membership_ideal_membership_bounds → Nonempty zeta_measure_structure → cross_domain_galois_bound

end almost_complex_lattice_automorphic.derivation_basis_structure
