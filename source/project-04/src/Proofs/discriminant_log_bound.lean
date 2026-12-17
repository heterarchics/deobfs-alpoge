module
public import Proofs.torsion_bound_weierstrass
public import Proofs.different_ideal_norm_bound_2
public import Proofs.log_bound_padic_valuation

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open NumberField Module Real

theorem discriminant_log_bound_alias : discriminant_log_bound_j_invariant_torsion := by
  intro F _ _
  have hN : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
  have key := log_N_bound_via_padic_valuation hN fun l hl => by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact abs_norm_different_ideal_bound hl
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  exact key

end valuation_height_bounds_4.entropy_structure
