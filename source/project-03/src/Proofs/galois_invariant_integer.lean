module
public import Proofs.valuation_rigidity_spectrum

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open bounded_height_framework.height_bound_implications.Core NumberField

def galois_invariant_element_is_integer : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : well_typed_assignment L) (q : ℕ) (y : L),
  Over w q → (∀ h, galois_ramification_condition w h → h y = y) → ∃ n : ℤ, normalized_valuation_ratio_core_diophantine_approximation w q y = n

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
