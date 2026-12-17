module
public import Proofs.valuation_rigidity_spectrum

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.differential_operator_structure
open bounded_height_framework.height_bound_implications.Core NumberField

def galois_invariant_element_is_integer : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : pair_type_of_A_F L) (q : ℕ) (y : L),
  Over w q → (∀ h, valuation_approximately_fixed w h → h y = y) → ∃ n : ℤ, normalized_valuation_ratio_core_diophantine_approximation w q y = n

end bounded_height_framework.height_bound_implications.differential_operator_structure
