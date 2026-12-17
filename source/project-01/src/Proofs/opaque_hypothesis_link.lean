import Proofs.ideal_saturation_main_2
import Proofs.taylor_expansion_mod_ideal

set_option autoImplicit false
namespace ideal_saturation_main_theorems

theorem k_namespace_opaque_implication : combinatorial_structure_probabilistic_independence_bounds_2 := fun _ _ _ _ G κ x h0 d =>
  ⟨formal_implicit_function.cons_derivations G κ x h0 fun z => d (((MvPolynomial.eval x).map_det _).trans z), formal_implicit_function.ker_eval_power_saturation x⟩

end ideal_saturation_main_theorems
