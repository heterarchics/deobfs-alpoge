module
public import Proofs.hensel_lift_interpolation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial NumberField bounded_height_framework_2.One bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

def absolute_value_extension : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def aeval_solution_absolute_value : Prop :=
  hasse_naturality_bound → power_series_factorization_existence → root_valuation_bound_hensel_lift_main_2 → nonarchimedean_bound_via_monic_polys → absolute_value_extension → schanuel_absolute_value_bound

theorem main_implication_from_conjunction (hE : absolute_value_extension) (hB : aeval_solution_absolute_value) : polynomial_evaluation_bounds :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
