module
public import Proofs.frame_curve_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure
open Polynomial bounded_height_framework.height_bound_conjectures.Frame

variable {F : Type} [Field F]

def discriminant_resultant_frame_product_formulas (f : F[X]) (t : F) : F := resultant (inverse_taylor_reversed f t) (derivative (inverse_taylor_reversed f t))

def sup_coeff_absolute_value (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ := ⨆ i, w (frame_coefficient_vector g i)

def normalization_constant_NM (N M : ℕ) : ℝ := 1 / ((N : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2))

def log_height_expression_def (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) (t y : F) (i : ℕ) : ℝ :=
  Real.log (w (frame_ratio_sequence N f t y i)) - normalization_constant_NM N f.natDegree * Real.log (w (discriminant_resultant_frame_product_formulas f t)) -
    ratio_mod_p N f.natDegree / (f.natDegree.factorial : ℝ) * Real.log (sup_coeff_absolute_value w (inverse_taylor_reversed f t))

def integrality_conditions_frame_product_formulas (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

end bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure
