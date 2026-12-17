module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

class valued_lattice (L : Type*) [Lattice L] where
  val : L → ℝ
  val_add_lattice : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export valued_lattice (val)

namespace valued_lattice
variable {L : Type*} [Lattice L] [valued_lattice L]
def rel (a b : L) : ℝ := val a - val (a ⊓ b)
def join_meet_val_diff (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
end valued_lattice

class valued_complete_lattice (L : Type*) extends CompleteLattice L, valued_lattice L where
  val_bot : val (⊥ : L) = 0
def top_val (L : Type*) [valued_complete_lattice L] : ℝ := val (⊤ : L)

class shifted_valued_lattice (L : Type*) [Lattice L] extends valued_lattice L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  val_filter_pad_mult : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  valuation_upper_bound_weighted_sum_evaluation : val base = 0
  shift_ge_base : ∀ s, 0 ≤ s → base ≤ shift s base

end entropy_decomposition_determinant
