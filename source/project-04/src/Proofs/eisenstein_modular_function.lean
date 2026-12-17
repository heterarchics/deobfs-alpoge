module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.Discriminant

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace ModularForm

def e4_cubed_over_discriminant (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

end ModularForm
