module
public import Proofs.uniform_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.uniform_filtration_lift_structure.pls_height_bound_system
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V.height_bound_system

def system_implication_property : Prop := ∀ (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ), 0 < ε → 1 ≤ e → 0 ≤ C →
  (∀ lead, S.lead_is_section lead → height_bound_property_pls_height_bound_system S lead d ε e C) → bounded_height_framework_2.V.pls_height_bound_system.height_bounded_by S d ε e C

end bounded_height_framework_2.diophantine_approximation_bounds.uniform_filtration_lift_structure.pls_height_bound_system
