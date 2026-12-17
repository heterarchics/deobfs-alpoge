module
public import Proofs.normalized_log_height_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem height_power_multiplicativity_from_normalization : height_power_from_main := by
  intro hB K _ _ a i
  rw [hB.1 K (a ^ i), hB.1 K a, Height.logHeight₁_zpow, Nat.cast_natAbs,
     Int.cast_abs, mul_div_assoc]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
