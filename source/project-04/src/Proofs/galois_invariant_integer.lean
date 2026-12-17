module
public import Proofs.valuation_rigidity_spectrum

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.differential_operator_structure
open bounded_height_framework.height_bound_implications.Core NumberField

def galois_invariant_element_is_integer : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : valuation_adic_condition L) (q : ℕ) (y : L),
  Over w q → (∀ h, valuation_approximately_fixed w h → h y = y) → ∃ n : ℤ, eventually_nonempty_reduction w q y = n

end bounded_height_framework.height_bound_implications.differential_operator_structure
