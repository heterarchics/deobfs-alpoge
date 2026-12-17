module

public import Mathlib
import Proofs.midpoint_convexity_integral

@[expose] public section

open Set
namespace entropy_decomposition_determinant

theorem midpoint_convex_implies_convex {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ z h, 0 ≤ h → 2 * f z ≤ f (z - h) + f (z + h)) : ConvexOn ℝ univ f := by
  refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz => ?_
  have hxz : 0 ≤ z - x := by linarith
  have key := midpoint_convexity_implies_nonpositive (g := fun t => (z - x) * (f t - f x) - (t - x) * (f z - f x)) (sub_nonneg.1 hxz)
    (by fun_prop) (fun t h hh _ _ => by nlinarith [mul_le_mul_of_nonneg_left (hm t h hh) hxz]) (by simp) (by simp)
    y ⟨hxy.le, hyz.le⟩
  rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)]
  linarith

end entropy_decomposition_determinant
