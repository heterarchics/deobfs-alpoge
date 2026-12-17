module
public import Proofs.valuation_rigidity_spectrum

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open bounded_height_framework.height_bound_implications.Core NumberField

def galois_invariant_element_is_integer : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : e7_structure L) (q : ℕ) (y : L),
  Over w q → (∀ h, valuation_approximately_fixed w h → h y = y) → ∃ n : ℤ, matrix_compatibility_under_map w q y = n

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
