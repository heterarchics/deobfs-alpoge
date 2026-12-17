module
public import Proofs.separable_char_p_valuation

@[expose] public section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace char_p_frobenius_coefficients

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

def newton_iteration_sequence (P : place_type_measure_minkowski_constructions k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (newton_iteration_sequence P g n - algebraMap k F (P.ev (newton_iteration_sequence P g n))) / P.u

def hensel_lift_root (P : place_type_measure_minkowski_constructions k F) (g : F) : k :=
  let N : ℕ := (-P.valuation_log_val g).toNat + 1
  P.ev (newton_iteration_sequence P (g * P.u ^ N) (N - 1))

variable (k) in
def reduce_element (x : F) (P : place_type_measure_minkowski_constructions k F) (h : F) : k := hensel_lift_root P (h * dual_derivation k P.u x)

end char_p_frobenius_coefficients
