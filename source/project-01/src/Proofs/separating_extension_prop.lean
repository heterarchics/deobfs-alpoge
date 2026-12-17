module
public import Proofs.dual_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual IntermediateField
open scoped NNReal

namespace independence_valuation_equivalence

def primitive_element_extension_property_separating_extensions_and_derivations_3 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E]
  [Algebra dual_algebraic_closure_Q Ω] (a : F →ₐ[dual_algebraic_closure_Q] Ω) (b : E →ₐ[dual_algebraic_closure_Q] Ω) (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  dual_algebra_compatibility a b → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T' → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (Fin.append (a ∘ T) (b ∘ T'))

def separating_extension_property : Prop := universal_property_template_valuation_independence_main_theorems fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F)
  (T' : Fin g' → E), dual_structure_full s (edge_point w b) T' → kahler_metric_condition s.v w (Fin.append (a ∘ T) (b ∘ T')) →
    approximation_property_comap b w (a ∘ T)

end independence_valuation_equivalence
end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
