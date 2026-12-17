module
public import Proofs.system_implication_property
public import Proofs.fast_growing_dependence_bounds
public import Proofs.elimination_height_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.uniform_filtration_lift_structure.pls_height_bound_system
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V.height_bound_system bounded_height_framework_2.V.primcodable_structure

def pls_implies_shifted_van_der_corput : Prop := system_implication_property → ∀ (G : ℕ → ℕ) (d : ℕ), good_basis_data G → uniform_height_bound_pls_height_bound_system G →
  height_bound_condition_elimination_height_bounds d (fun n => G (n + d)) (fun n => G (n + d))

end bounded_height_framework_2.diophantine_approximation_bounds.uniform_filtration_lift_structure.pls_height_bound_system
