module
public import Proofs.squarefree_value_density_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace bezout_derivative_condition

theorem clear_denominators_polynomial (p : ℚ[X]) :
    ∃ (N : ℤ) (q : ℤ[X]), N ≠ 0 ∧ q.map (Int.castRingHom ℚ) = C (N : ℚ) * p := by
  obtain ⟨b, bm_def, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors ℤ) p,
    mem_nonZeroDivisors_iff_ne_zero.mp bm_def, ?_⟩
  rw [← algebraMap_int_eq, hb, zsmul_eq_mul, ← C_eq_intCast]

end bezout_derivative_condition

theorem bezout_derivative_condition_holds : bezout_derivative_condition := by
  intro f hf
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨N₁, a', hN₁, ha'⟩ := bezout_derivative_condition.clear_denominators_polynomial a
  obtain ⟨N₂, b', hN₂, hb'⟩ := bezout_derivative_condition.clear_denominators_polynomial b
  refine ⟨C N₂ * a', C N₁ * b', N₁ * N₂, mul_ne_zero hN₁ hN₂, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, ← Polynomial.derivative_map, ha', hb']
  simp only [Int.coe_castRingHom, Int.cast_mul]
  calc C (N₂ : ℚ) * (C (N₁ : ℚ) * a) * f.map (Int.castRingHom ℚ)
        + C (N₁ : ℚ) * (C (N₂ : ℚ) * b) * derivative (f.map (Int.castRingHom ℚ))
      = C ((N₁ : ℚ) * N₂) * (a * f.map (Int.castRingHom ℚ) + b * derivative (f.map (Int.castRingHom ℚ))) := by
        rw [C_mul]; ring
    _ = C ((N₁ : ℚ) * N₂) := by rw [hab, mul_one]

end bounded_height_framework.squarefree_value_density_3
