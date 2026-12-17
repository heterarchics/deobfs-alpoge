import Proofs.abelian_variety_heights
import Proofs.vanishing_set_submodule
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.orbit_set_is_closed : theta_abelian_variety_heights.transcendence_conditions := fun _ _ _ _ _ L h =>
  ⟨theta_abelian_variety_heights.P.algebraically_closed_in_subfield.exp_image (L := L) (lw := theta_abelian_variety_heights.ad_equiv_t_scalar_action L) (fun _ _ _ => rfl) h.ne h.add, fun k m => theta_abelian_variety_heights.P.algebraically_closed_in_subfield.lift_to_over_mk (L := L) (lw := theta_abelian_variety_heights.ad_equiv_t_scalar_action L) (fun _ _ _ => rfl) h.ne h.add k m⟩
