module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Auxiliary.single_coord_dependence
public import Auxiliary.sorting_network_permutation_bounds
public import Auxiliary.multilinear_expansion_distance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Auxiliary.encode_decode_modular

@[expose] public section
set_option linter.unusedSectionVars false
namespace combinatorial_variance_and_discrepancy
class Val where
  K : Type
  [choice_I2_lower_bound : Field K]
  [choice_alpha_exponential_bound : Fintype K]
attribute [instance] Val.choice_I2_lower_bound Val.choice_alpha_exponential_bound
open Finset cone_color_count Classical
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm encode_eq_sum encode_lt_two_pow)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end combinatorial_variance_and_discrepancy
