import Mathlib

namespace invariant_function_structure.mellin_transform_zeta.V_sum

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def dirichlet_cross_term (x y : mixedSpace K) : ℝ :=
  ∑ v, x.1 v * y.1 v + ∑ w, 2 * (x.2 w * y.2 w).re

noncomputable def gaussian_weighted_product (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (z : mixedSpace K) : ℂ :=
  (∏ v ∈ A, ((z.1 v : ℝ) : ℂ)) *
    exp (-((Real.pi * (∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2) : ℝ) : ℂ))

noncomputable def mixed_space_fourier_transform (g : mixedSpace K → ℂ) (b : mixedSpace K) : ℂ :=
  ∫ z, g z * exp (-((2 * Real.pi * dirichlet_cross_term K z b : ℝ) : ℂ) * I)

end invariant_function_structure.mellin_transform_zeta.V_sum
