module
public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

section

attribute [-instance] V_structure.charZero_instance_V_K

theorem log_height_pair_eq_log_height_one_kahler_differential_scheme_theory_3 : log_height_pair_eq_log_height_one_kahler_differential_scheme_theory_2 := by
  intro F _ _ x
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap]

end

end bounded_height_framework.V.extended_scheme_height_properties
