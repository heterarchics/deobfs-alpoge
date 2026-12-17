module

public import Proofs.cubic_moment_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds

namespace ceil_inverse_bound_2

theorem ceil_inverse_bound {ε : ℝ} (hε : 0 < ε) : (1 / ((⌈1 / ε⌉₊ : ℕ) + 1) : ℝ) ≤ ε := by
  have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hε] at h1
  nlinarith

end ceil_inverse_bound_2

open ceil_inverse_bound_2 in
theorem instance_cubic_moment_bounds : ceil_inverse_bound_2 := by
  intro K hK ε hε N hN s c
  have valuation_bound_submodule_2 : 0 < N := hN
  have h_factorization_8 := hK ⌈1 / ε⌉₊ N valuation_bound_submodule_2 s c
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (N : ℤ) (2 * N)).filter
      fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c) (by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    exact ⟨fun i => Finset.mem_Icc.mp (hx.1 i), hx.2⟩)
  refine h_factorization_8.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (ceil_inverse_bound hε)

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
