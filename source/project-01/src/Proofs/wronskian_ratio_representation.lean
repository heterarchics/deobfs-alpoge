import Proofs.transcendence_witness
import Proofs.algebraic_dependence_degree
set_option autoImplicit false

namespace transcendence_main_conjectures.wronskian_derivation_frames

theorem rel : transcendence_main_conjectures.poly_property_implication := ⟨_, degree_bound_algebraic_dependence.swap_sum_components, fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => degree_bound_algebraic_dependence.from_avg hN X L ξ a b c h ha hb⟩

end transcendence_main_conjectures.wronskian_derivation_frames
