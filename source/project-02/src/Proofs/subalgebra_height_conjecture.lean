import Proofs.bounded_coefficient_height

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2

def graded_index_type : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (A : Subalgebra F F⸨X⸩) (χ : Fin 2 → A →ₐ[F] F) (I : Ideal A), smooth_subalgebra_with_pole_count g A ∧ cast_succ_2 A F = A ∧
    Function.Injective χ ∧ (I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (A ⧸ I) = 2) ∧ ∀ m : ℕ, 0 < m → ∃ η θ : F⸨X⸩,
      (laurent_series_derivative_span_condition m A η ∧ bounded_coefficient_condition_height_bound_conjectures_3 m χ η ∧ η.coeff 0 ≠ 0 ∧ ∀ σ, complex_integral_derivative_condition m A η σ) ∧
      (laurent_series_derivative_span_condition m A θ ∧ bounded_coefficient_condition_height_bound_conjectures_3 m χ θ ∧ θ.coeff 0 ≠ 0 ∧ ∀ v, integer_valued_on_kernel m A θ v) ∧
      {v : FinitePlace F | v (θ.coeff 0) ≠ 1}.Finite

end bounded_height_framework.height_bound_conjectures_2
