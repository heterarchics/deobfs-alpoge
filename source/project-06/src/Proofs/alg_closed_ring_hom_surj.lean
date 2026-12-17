module
public import Proofs.weierstrass_point_map

@[expose] public section

namespace valuation_height_bounds_3

theorem alg_closed_ring_hom_surjective_on_algebraic {K : Type} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) {z : ℂ}
    (hz : IsAlgebraic ℚ z) : z ∈ ι.range := by
  have : CharZero K := ι.charZero
  have hp : minpoly ℚ z ≠ 0 := minpoly.ne_zero hz.isIntegral
  have bounded_integral_power_and_root : (((minpoly ℚ z).map (algebraMap ℚ K)).map ι).IsRoot z := by
    rw [Polynomial.map_map, Subsingleton.elim (ι.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ),
      Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  exact (IsAlgClosed.splits _).mem_range_of_isRoot
    (Polynomial.map_ne_zero hp) bounded_integral_power_and_root

end valuation_height_bounds_3
