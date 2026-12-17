import Proofs.irreducibility_height_bounds
import Proofs.root_height_house_bounds

namespace bounded_height_framework.irreducibility_height_bounds

theorem height_bound_polynomial_root_instance : log_height_bounds_2 := by
  intro n F _ _ A t L hA _ hL ht
  have h0 : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) (hL 0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (height_bound_transcendence.house_bound_from_coeff_log hA hL ht).trans ?_
  nlinarith

end bounded_height_framework.irreducibility_height_bounds
