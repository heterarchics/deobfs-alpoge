module
public import Proofs.dual_conjecture
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open smooth_frame_approximation_height_bounds

def dual_spectrum_kahler : Prop := number_field_forall fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g), m.analytic_extension_into_cone →
  lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) → m.adjusted_height ≠ ⊥

def dual_main_hypotheses : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → germ_adjoin_finite_dim → dual_valuation_bounds → dual_subfield_closure → dual_spectrum_kahler

def dual_extended_conclusion : Prop := germ_adjoin_finite_dim → dual_field_transfer → dual_map_properties → witt_vector_poly_eval → choice_admissibility → dual_spectrum_kahler → height_to_conductor_bound →
  ∀ R C C', dual_height_bound_statement_dual_space_heights R C → dual_bound_linear_in_height C' → dual_existence_vanishing

end bounded_height_framework_2.gaussian_theta_transformations.Dual
