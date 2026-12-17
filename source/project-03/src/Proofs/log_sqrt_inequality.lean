module
public import Proofs.height_bound_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private theorem log_one_plus_le_sqrt {u : ℝ} (hu : 0 ≤ u) : Real.log (u + 1) ≤ Real.sqrt u := by
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have exp_nilpotent_intertiner := Real.sum_le_exp_of_nonneg hs0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at exp_nilpotent_intertiner
  rw [Real.log_le_iff_le_exp (by linarith)]
  nlinarith [mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 3 / 2))]

theorem log_inequality_elementary_height_and_lattice_definitions_2 : log_inequality_elementary_height_and_lattice_definitions_3 := by
  intro u a b hu hb h
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : u ≤ a + b * Real.sqrt u := by
    linarith [mul_le_mul_of_nonneg_left (log_one_plus_le_sqrt hu) hb]
  nlinarith [sq_nonneg (b - Real.sqrt u)]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
