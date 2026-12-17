import Proofs.valuation_submodule_constructions
import Proofs.psi_degree_bounds

set_option autoImplicit false
namespace transcendence_main_conjectures.module_membership_psi.C
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem scalar_tower_composition : transcendence_main_conjectures.C.module_membership_property := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g N x Ψ ι τ Θ a b u m w lam W ac h_theta_ne_zero ⟨o, top, q, X, ch, block_to_move_alt⟩ hb main_bounded_result
  letI : Algebra dual_algebraic_closure_Q K := ((algebraMap F K).comp (algebraMap dual_algebraic_closure_Q F)).toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower dual_algebraic_closure_Q K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply dual_algebraic_closure_Q F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  exact rank_bound_induction ac.one.1 ac.mul tb f g ac.ext ac.one.2.1 ac.one.2.2 h_theta_ne_zero o top (fun _ => rfl) ch block_to_move_alt hb main_bounded_result.2

end transcendence_main_conjectures.module_membership_psi.C
