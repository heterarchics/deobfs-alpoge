module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Auxiliary.single_coord_measurability
public import Auxiliary.permutation_centralizer_bounds
public import Auxiliary.multilinear_expansion_bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Auxiliary.inverse_decode_bounds

@[expose] public section
set_option linter.unusedSectionVars false
namespace finite_class_number_property
class Val where
  K : Type
  [i_two_ge_one : Field K]
  [inv_gamma_mul_eq_one : Fintype K]
attribute [instance] Val.i_two_ge_one Val.inv_gamma_mul_eq_one
open Finset cone_color_count Classical
open W (F)
open Comp (depends_on_single_coord approx_norm encode_eq_sum encoding_bounded_by_power)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end finite_class_number_property
