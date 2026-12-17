module

public import Proofs.valuation_log_sum_conditions

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial

theorem separable_iff_nonzero_discriminant_valuation_height_bounds_5_3 : separable_iff_nonzero_discriminant_valuation_height_bounds_5_2 := by
  intro f hf
  set g := f.map (Int.castRingHom ℚ) with def_g_def
  have hg : g.Monic := hf.map _
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · obtain rfl : f = 1 := eq_one_of_monic_natDegree_zero hf h0
    have h1 : (1 : ℤ[X]).discr = 1 := by simpa using discr_C (1 : ℤ)
    simp [g, h1]
  have total_coeff_degree : g.natDegree = f.natDegree := hf.natDegree_map _
  have hres : resultant g (derivative g) =
      resultant g (derivative g) f.natDegree (f.natDegree - 1) := by
    rw [natDegree_derivative, total_coeff_degree]
  rw [separable_def, ← isUnit_resultant_iff_isCoprime hg, isUnit_iff_ne_zero, hres, def_g_def,
    derivative_map, resultant_map_map, resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos),
    hf.leadingCoeff]
  simp

end valuation_height_bounds_4
