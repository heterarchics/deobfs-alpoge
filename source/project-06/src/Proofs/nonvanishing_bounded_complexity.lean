module
public import Proofs.bounded_complexity_integrality
public import Mathlib.Combinatorics.Nullstellensatz

public section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

theorem nonvanishing_point_exists_bounded_complexity_framework_3 : nonvanishing_point_exists_bounded_complexity_framework_2 := by
  intro F σ _ _ _ P D hP hD
  classical
  by_contra h
  push Not at h
  refine hP (eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → F)) (fun i => ?_) (fun x hx => ?_))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans hD)
  · choose n hn hnx using fun i => Finset.mem_image.mp (hx i)
    have hx' : x = fun i => (n i : F) := funext fun i => (hnx i).symm
    subst hx'
    exact h n fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hn i))

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
