module
public import Proofs.cubic_fourier_moments

@[expose] public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds

namespace interval_difference_bound

theorem abs_diff_bound_in_interval {N a b : ℤ} (ha : 2 * N ≤ a ∧ a ≤ 4 * N) (hb : 2 * N ≤ b ∧ b ≤ 4 * N) :
    3 * |a - b| ≤ a + b := by
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end interval_difference_bound

open interval_difference_bound in
theorem main_theorem_24 : interval_difference_bound := by
  intro N x hx
  have h := fun i => Finset.mem_Icc.mp (hx i)
  obtain ⟨h0, k_nonneg⟩ := h 0
  obtain ⟨h1, h_coeff_eq_5⟩ := h 1
  obtain ⟨h2, h2'⟩ := h 2
  obtain ⟨h3, h_g3_fixed⟩ := h 3
  simp only [Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_diff_bound_in_interval (N := (N : ℤ)) (a := x 0 + x 1) (b := x 2 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 + x 1 - x 2 - x 3 = x 0 + x 1 - (x 2 + x 3) by ring]
    linarith
  · have := abs_diff_bound_in_interval (N := (N : ℤ)) (a := x 0 + x 2) (b := x 1 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 + x 2 - x 3 = x 0 + x 2 - (x 1 + x 3) by ring]
    linarith
  · have := abs_diff_bound_in_interval (N := (N : ℤ)) (a := x 0 + x 3) (b := x 1 + x 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 - x 2 + x 3 = x 0 + x 3 - (x 1 + x 2) by ring]
    linarith
  · ring

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
