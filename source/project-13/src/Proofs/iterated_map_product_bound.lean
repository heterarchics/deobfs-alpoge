import Proofs.fast_growing_iterate_bounds

section

namespace bounded_height_framework.V.algebraic_independence_bounding
variable {G G' : ℕ → ℕ}

namespace good_function_structure_probabilistic_independence_bounds

theorem entropy_subadditive (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy])
      (h.iterate_grow_power_bound (i := i) (b := b) (y := 2) le_rfl (by omega))

end good_function_structure_probabilistic_independence_bounds

end bounded_height_framework.V.algebraic_independence_bounding
