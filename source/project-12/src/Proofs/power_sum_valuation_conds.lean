import Proofs.eighth_power_conjecture_variants

namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.valuation_derivation_framework

def eighth_power_sum_condition : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (a : Fin 4 → L), transcendental_degree_one_with_rational_algebraic ℂ L → kaehler_differential_rank ℂ L ≤ 1 →
  a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → (¬ ∃ (g : L) (c : Fin 4 → ℂ), ∀ i, a i = algebraMap ℂ L (c i) * g) →
  a 0 ^ 8 = a 1 ^ 8 ∨ a 0 ^ 8 = a 2 ^ 8 ∨ a 0 ^ 8 + a 3 ^ 8 = 0 ∨ eighth_power_decomposition (closure_set a)

def bounded_valuations_implies_structure_conjunction : Prop := bounded_valuations_implies_structure_valuation_derivation_framework → conjecture_variant_padic → valuation_family_main_theorem.wronskian_linear_combination → valuation_family_main_theorem.derivation_valuation_existence_valuation_family_main_theorem → conjecture_variant_1 → eighth_power_sum_condition

end bounded_height_framework.valuation_derivation_core
