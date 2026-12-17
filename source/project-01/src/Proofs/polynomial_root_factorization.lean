import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace bounded_height_framework_2.schneider_transcendence_height.transcendental_derivation_valuation

open Polynomial

private theorem aeval_factorization_roots {E L : Type} [Field E] [IsAlgClosed E] [Field L]
    [Algebra E L] (p : E[X]) (t : L) :
    aeval t p = algebraMap E L p.leadingCoeff * (p.roots.map fun a => t - algebraMap E L a).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm]
  simp [map_multiset_prod, Multiset.map_map]

theorem evaluation_of_sl2_at_point (E L : Type) [Field E] [IsAlgClosed E] [Field L] [Algebra E L] (t z : L)
    (hz : z ∈ IntermediateField.adjoin E {t}) (norm_nonneg_z : z ≠ 0) :
    ∃ (c : E) (P Q : Multiset E), c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := E) z).1 hz
  have hp : p ≠ 0 := by rintro rfl; simp at norm_nonneg_z
  have hq : q ≠ 0 := by rintro rfl; simp at norm_nonneg_z
  refine ⟨p.leadingCoeff / q.leadingCoeff, p.roots, q.roots,
    div_ne_zero (leadingCoeff_ne_zero.2 hp) (leadingCoeff_ne_zero.2 hq), ?_⟩
  rw [aeval_factorization_roots, aeval_factorization_roots, map_div₀]
  ring

end bounded_height_framework_2.schneider_transcendence_height.transcendental_derivation_valuation
