module

public import Mathlib
import Proofs.midpoint_convexity_integral

@[expose] public section

open Set
namespace entropy_decomposition_determinant

theorem midpoint_convexity_implies_convex_on {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ z h, 0 ≤ h → 2 * f z ≤ f (z - h) + f (z + h)) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  wlog hpq : p < q generalizing p q a b
  · rcases (not_lt.1 hpq).eq_or_lt with rfl | h
    · simp [← add_mul, hab]
    · simpa [add_comm] using this q trivial p trivial b a hb ha (by linarith) h
  obtain rfl : a = 1 - b := by linarith
  have hq := sub_ne_zero.2 hpq.ne'
  have := midpoint_concavity_nonpositive (g := fun u => f u - f p - (f q - f p) / (q - p) * (u - p))
    hpq.le (by fun_prop) (fun c h hh _ _ => by linarith [hm c h hh]) (by simp)
    (by field_simp; ring) ((1 - b) * p + b * q) ⟨by nlinarith, by nlinarith⟩
  have hs : (f q - f p) / (q - p) * ((1 - b) * p + b * q - p) = b * (f q - f p) := by
    field_simp; ring
  linarith

end entropy_decomposition_determinant
