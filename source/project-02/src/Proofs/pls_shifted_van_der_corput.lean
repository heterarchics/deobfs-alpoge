module
public import Proofs.system_implication_property
public import Proofs.fast_growing_dependence_bounds
public import Proofs.elimination_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence bounded_height_framework.V.algebraic_independence_bounding

def pls_implies_shifted_van_der_corput : Prop := system_implication_property → ∀ (G : ℕ → ℕ) (d : ℕ), good_function_structure_probabilistic_independence_bounds G → uniform_height_bound_pls_height_bound_system G →
  height_bound_condition_elimination_height_bounds d (fun n => G (n + d)) (fun n => G (n + d))

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
