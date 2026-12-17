module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Auxiliary.field_abbreviation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

noncomputable def is_unit_of_is_unit_submodule (p : Prop) : F := if p then 1 else 0
lemma prop_to_field_indicator_unfold (a : F) : is_unit_of_is_unit_submodule (a = 1) = a := by
  have : ∀ a : F, a ≠ 1 → 0 = a := by decide
  unfold is_unit_of_is_unit_submodule; split_ifs with h
  exacts [h.symm, this a h]

def depends_on_single_coord {ι : Type} (f : (ι → F) → F) : Prop := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → F}
lemma depends_on_single_coord.G_base_variable (i : ι) : depends_on_single_coord fun x => x i := ⟨i, id, fun _ => rfl⟩
lemma depends_on_single_coord.const [Nonempty ι] (c : F) : depends_on_single_coord fun _ : ι → F => c := ⟨Classical.arbitrary ι, fun _ => c, fun _ => rfl⟩
lemma depends_on_single_coord.map (h : depends_on_single_coord Φ) (ψ : F → F) : depends_on_single_coord fun x => ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x => congrArg ψ (e x)⟩
lemma depends_on_single_coord.multi_poly_index_map (h : depends_on_single_coord Φ) (r : ι → κ) : depends_on_single_coord fun x : κ → F => Φ fun i => x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ => e _⟩
lemma depends_on_single_coord.depends_on_single_coord_if {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F} {g : ¬ p → (ι → F) → F} (hf : ∀ h, depends_on_single_coord (f h))
    (hg : ∀ h, depends_on_single_coord (g h)) : depends_on_single_coord fun x => if h : p then f h x else g h x := by
  by_cases h : p <;> simp only [h, dite_true, dite_false]
  exacts [hf _, hg _]

def fin_function_fin_equiv_combinatorics {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma encode_lt_two_pow {n} (a : Fin n → F) : fin_function_fin_equiv_combinatorics a < 2 ^ n := Fin.is_lt _
lemma encode_eq_sum {n} (a : Fin n → F) : fin_function_fin_equiv_combinatorics a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma encode_injective_combinatorics {n} : Function.Injective (fin_function_fin_equiv_combinatorics (n := n)) := fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

end Comp
