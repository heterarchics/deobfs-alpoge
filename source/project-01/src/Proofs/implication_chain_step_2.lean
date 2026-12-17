import Proofs.bounded_integral_coefficients
import Proofs.valuation_ideal_bounds
set_option autoImplicit false

namespace derivation_frame_existence

theorem spec_inclusion_compatibility : field_structure_main_convergence := by
  refine fun n r => ⟨(2 ^ r) ^ n + n, fun K _ _ h S g hg => ?_⟩
  obtain ⟨γ, b, index_three, box_power, hb⟩ := valuation_ideal_bounds.lift_concat (valuation_ideal_bounds.periodic_additive_map_identity K) S g hg
  rw [h] at box_power
  exact ⟨γ, b, index_three, box_power.trans (valuation_ideal_bounds.bound n r (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))), hb⟩

end derivation_frame_existence
