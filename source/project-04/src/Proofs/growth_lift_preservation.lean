import Proofs.height_bound_lift
import Proofs.iterated_growth_bound_2

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

def complexity_bound_def (G : ℕ → ℕ) : Prop :=
  height_bound_valuation_framework.approximation_teichmuller (fun g _ => G g) fun g _ d L => G g * (L / d + (1 + Real.log d) ^ G g)

def lift_preserves_good_growth_lift_preservation_main_theorems_2 : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → distance_completeness.geometric_height_bound_statements.valuation_subring_existence_statement → ∀ G G',
  Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G → transcendence_height_bounds.derivation_extension_algebraic_approximation_derivation_extension G → derivation_valuation_main.transcendence_basis_existence_derivation_valuation_main G → valuation_ring_approximation_lift_preservation_main_theorems G'

def lift_preserves_good_growth_with_bound : Prop := height_bound_specialization.bad_place_height_formula → adelic_structure.conductor_properties_conjecture → ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) →
  Lift G G' → size_bound_class.entropy_admissibility G → degree_balance_existence G →
    (height_bound_valuation_framework.height_bound_mL_over_d_variant G₀ → height_bound_variant_one_lift_preservation_main_theorems G') ∧ (complexity_bound_def G₀ → height_bound_variant_two_lift_preservation_main_theorems G')

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
