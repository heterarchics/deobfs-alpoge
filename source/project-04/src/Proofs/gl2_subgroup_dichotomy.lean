module

public import Proofs.gl2_subgroup_dichotomy_3
public import Proofs.gl2_subgroup_trichotomy_2

@[expose] public section

namespace valuation_height_bounds_4

theorem dichotomy_gl2_subgroup_holds : dichotomy_gl2_subgroup :=
  fun p _ G ↦ gl2_subgroup_trichotomy_valuation_height_bounds_5 p G

end valuation_height_bounds_4
