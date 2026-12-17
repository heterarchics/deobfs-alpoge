module
public import Proofs.dual_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.integrality_criterion_valuation
open NumberField smooth_frame_approximation_height_bounds Dual

def coefficient_integrality_property_integrality_criterion_valuation : Prop := dual_structure_bundle → number_field_forall fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
  (O : Subalgebra (𝓞 L) K), lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) → is_adic_ring_condition L O →
    (∀ c : L, algebraMap L K c ∈ O) → differential_form_generated_by L (O : Set K) (m.canonical_kahler_generator L K)

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.integrality_criterion_valuation
