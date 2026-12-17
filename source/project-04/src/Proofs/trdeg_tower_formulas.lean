import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth.C
open scoped TensorProduct
open IntermediateField
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E E' Φ : IntermediateField k Ω}
theorem trdeg_tower_formula (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] : Algebra.trdeg K L + Algebra.trdeg L M = Algebra.trdeg K M := trdeg_add_eq K L
theorem trdeg_extension_additivity (h : E ≤ Φ) : Algebra.trdeg k E + Algebra.trdeg E (extendScalars h) = Algebra.trdeg k Φ :=
  trdeg_tower_formula k E (extendScalars h)
theorem zero_trdeg_implies_algebraic (h : E ≤ Φ) (hm : Algebra.trdeg E (extendScalars h) = 0) : ∀ a ∈ Φ, IsAlgebraic E a := fun a ha =>
  ((trdeg_eq_zero_iff.1 hm).isAlgebraic ⟨a, ha⟩).algHom (extendScalars h).val
theorem eq_trdeg_quotient (h : E ≤ Φ) (s : Set Ω) (hs : s ⊆ Φ) (halg : ∀ g ∈ Φ, IsAlgebraic (adjoin k s) g) :
    Algebra.trdeg E (adjoin E s) = Algebra.trdeg E (extendScalars h) := by
  have h1 : adjoin E s ≤ extendScalars h := adjoin_le_iff.2 hs
  have h2 : adjoin k s ≤ (adjoin E s).restrictScalars k := adjoin_le_iff.2 (subset_adjoin E s)
  haveI : Algebra.IsAlgebraic (adjoin E s) (extendScalars h1) := ⟨fun g =>
    (isAlgebraic_algHom_iff (extendScalars h1).val Subtype.val_injective).1
      (IsAlgebraic.tower_top_of_subalgebra_le (A := (adjoin k s).toSubalgebra)
        (B := ((adjoin E s).restrictScalars k).toSubalgebra) h2 (halg g g.2))⟩
  rw [← trdeg_extension_additivity h1, trdeg_eq_zero (R := adjoin E s), add_zero]
theorem trdeg_extend_scalars_le_trdeg (h : E ≤ Φ) : Algebra.trdeg E (extendScalars h) ≤ Algebra.trdeg k Φ := le_add_self.trans (trdeg_extension_additivity h).le
theorem bounded_trdeg_implies_algebraic (h' : E' ≤ E) (h : E ≤ Φ) {m : ℕ} (hm : Algebra.trdeg E (extendScalars h) = m)
    (hm' : Algebra.trdeg E' (extendScalars (h'.trans h)) ≤ m) : ∀ a ∈ E, IsAlgebraic E' a := by
  refine zero_trdeg_implies_algebraic h' ?_
  have h1 : extendScalars h' ≤ extendScalars (h'.trans h) := h
  have h2 : Algebra.trdeg (extendScalars h') (extendScalars h1) = m := hm
  rw [← trdeg_extension_additivity h1, h2] at hm'
  exact nonpos_iff_eq_zero.1 ((Cardinal.add_nat_le_add_nat_iff m).1 (by rwa [zero_add]))

end
end reduction_valuation_roth.C
