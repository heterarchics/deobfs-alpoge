import Proofs.derivations_tau_algebraicity
import Proofs.submodule_growth_bounds
set_option autoImplicit false

namespace derivation_approximation_framework.submodule_growth_bound

theorem main_result_instance_submodule_growth_bound : derivation_approximation_framework.submodule_growth_bound_derivation_approximation_framework := fun _ _ _ _ _ _ U d h hd => ⟨submodule_power_dim_bound U d h hd, fun _ => (submodule_power_dim_bound U d h hd).elim fun _ w => polynomial_growth_submultiplicative w⟩

end derivation_approximation_framework.submodule_growth_bound
