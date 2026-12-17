module
public import Proofs.valuation_rigidity_spectrum

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence
open bounded_height_framework_2.height_bound_implications.Core NumberField

def galois_invariant_element_is_integer : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : homogeneous_prime_annihilator L) (q : ℕ) (y : L),
  Over w q → (∀ h, galois_ramification_condition w h → h y = y) → ∃ n : ℤ, fiber_over_set w q y = n

end bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence
