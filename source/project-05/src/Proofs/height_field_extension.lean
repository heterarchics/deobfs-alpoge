module
public import Proofs.schinzel_height_bounds
public import Proofs.height_degree_formula

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Height Module

private theorem log_height_mul_finrank (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have discrete_gaussian_lattice : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← discrete_gaussian_lattice, bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.mul_height_degree, Real.log_pow]

theorem height_invariant_under_field_extension_valuation_height_bounds_5_2 : height_invariant_under_field_extension_valuation_height_bounds_5_3 := by
  intro K F _ _ _ _ _ z
  have _ : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hk : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, log_height_mul_finrank, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  rw [mul_comm (finrank ℚ K : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end valuation_height_bounds_4
