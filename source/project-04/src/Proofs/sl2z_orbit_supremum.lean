module

public import Mathlib.NumberTheory.Modular

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

def sup_im_sl2z_orbit (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

end modular_forms_q_expansion
