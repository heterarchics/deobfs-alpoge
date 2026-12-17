import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

noncomputable def real_place_product_times_gaussian (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) : ℂ :=
  (∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ)) *
    exp (-((Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2 : ℝ) : ℂ))

noncomputable def real_place_exp_product (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) : ℂ :=
  ((∏ v ∈ A, Real.exp (log_space_weight y v.1 / 2) : ℝ) : ℂ)

end mellin_transform_zeta

end invariant_function_structure
