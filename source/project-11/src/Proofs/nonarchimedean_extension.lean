import Proofs.hensel_lift_transcendence

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial NumberField witt_vector_height_assembly.hensel_lift_transcendence

def absolute_value_extension : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
    (w' : AbsoluteValue L ℝ), IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def aeval_solution_absolute_value : Prop :=
  divisibility_height_bounds_2 → power_series_factorization_property → root_valuation_bound_hensel_lift_transcendence → nonarchimedean_root_valuation_bound → absolute_value_extension → norm_and_recursive_inequality_bounds

theorem main_implication_from_conjunction (hE : absolute_value_extension) (hB : aeval_solution_absolute_value) : polynomial_evaluation_bounds :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
