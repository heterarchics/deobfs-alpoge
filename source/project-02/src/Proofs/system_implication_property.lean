module
public import Proofs.uniform_height_bound_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence

def system_implication_property : Prop := ∀ (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ), 0 < ε → 1 ≤ e → 0 ≤ C →
  (∀ lead, S.lead_is_section lead → height_bound_property_pls_height_bound_system S lead d ε e C) → bounded_height_framework.V.pls_height_bound_system.height_bounded_by S d ε e C

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
