module
public import Proofs.discriminant_resultant_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure
open Polynomial NumberField Module bounded_height_framework.height_bound_conjectures.Frame

def product_formula_for_polynomial : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), frame_coefficient_vector g ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (sup_coeff_absolute_value w.1 g)).Finite ∧
    (g.natDegree.factorial : ℝ) * frame_height g =
      ∑ v : InfinitePlace F, v.mult * Real.log (sup_coeff_absolute_value v.1 g) + ∑ᶠ w : FinitePlace F, Real.log (sup_coeff_absolute_value w.1 g)

def product_formula_element : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (w x)).Finite ∧
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def product_formula_natural_number : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 1 ≤ n →
  (Function.support fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))).Finite ∧
    ∑ᶠ w : FinitePlace F, Real.log (max 1 (w (n : F)⁻¹)) = finrank ℚ F * Real.log n

def support_finiteness_tuple : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (x : ι → F),
  (∀ i, x i ≠ 0) → ∀ q : FinitePlace F → ι, (Function.support fun w : FinitePlace F => Real.log (w (x (q w)))).Finite

end bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure
