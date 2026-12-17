import Proofs.transcendence_conditions
import Proofs.jacobian_transcendence_basis
set_option autoImplicit false

namespace transcendence_main_conjectures.jacobian_transcendence
theorem subst_preserves_property : transcendence_main_conjectures.smooth_implies_ratio_property := fun _ _ _ _ _ _ _ _ _ _ z _ f _ _ ξ top sum_is_type_fn q hq =>
  have := sum_is_type_fn.formallySmooth
  base_to_add_hom ξ top z f.tb q fun _ m => hq m
end transcendence_main_conjectures.jacobian_transcendence
