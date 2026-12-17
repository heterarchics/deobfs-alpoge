import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial NumberField

variable {L : Type} [Field L] [NumberField L]

def pair_det (u u' : Fin 2 → L) : L := u 0 * u' 1 - u 1 * u' 0

noncomputable def place_max_pair (w : FinitePlace L) (u : Fin 2 → L) : ℝ := max (w (u 0)) (w (u 1))

noncomputable def place_ratio_pair (w : FinitePlace L) (u u' : Fin 2 → L) : ℝ :=
  w (pair_det u u') / (place_max_pair w u * place_max_pair w u')

noncomputable def place_log_bound (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) : ℝ :=
  Real.log (max 1 (place_ratio_pair w u u' ^ D / w (p : L)))

end height_comparison_framework
