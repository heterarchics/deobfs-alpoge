module
public import Auxiliary.nat_pow_cast_real
public import Auxiliary.molin_kernel_matrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : indexed_function K V → ℝ} {u v w : V}

lemma negative_eq_zero {p : Prop} (h : ¬ p) : (of_submodule p : K) = 0 := by
  simp [of_submodule, h]

variable [DecidableEq ι]

end cone_color_count
