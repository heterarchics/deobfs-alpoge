import Proofs.cone_law_height_bound
import Proofs.differential_transcendence_construction
import Proofs.abelian_variety_nullstellensatz

namespace abelian_variety_computability

open valuation_height_bounds_3.derivation_height_main bounded_height_framework.V.algebraic_independence_bounding

def height_discriminant_bounds_2 : Prop := power_annihilation → property_jacobian_ideal → ∀ G G', level_relation 1 G G' → bigraded_wronskian_height G →
  height_bound_or_additive_subgroup G → height_bound_statement_abelian_variety_computability G' (shifted_bound_function_algebraic_independence_bounding G')

def alternative_conjecture_statement_abelian_variety_computability : Prop := power_annihilation → homogeneous_eval_and_closed_set_polynomials → property_jacobian_ideal → cone_existence_property_abelian_variety_computability

end abelian_variety_computability
