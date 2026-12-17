import Proofs.derivation_filtration
import Proofs.localized_subalgebra_jacobian

set_option autoImplicit false
namespace derivation_approximation_framework.valuation_approximation_main
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem key_ideal_membership_step_main : derivation_approximation_framework.key_ideal_membership_step := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g M x Ψ a X l e h δ lam W ρ w c c₀ a_anticommutes_with_b sub top ch eisenstein_lambert_series trivial_type_class main_bounded_result hρ γ hγ v ratio_le_sum_cross
  letI : Algebra dual_algebraic_closure_Q K := ((algebraMap F K).comp (algebraMap dual_algebraic_closure_Q F)).toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower dual_algebraic_closure_Q K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply dual_algebraic_closure_Q F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  obtain rfl := ch.mon.1
  exact degree_bound_structure.main_valuation_bound_localized_subalgebra_jacobian tb f g (fun _ m => Submodule.subset_span m) a_anticommutes_with_b.one.1 a_anticommutes_with_b.mul a_anticommutes_with_b.wr a_anticommutes_with_b.ext sub top ch.ne.1 ch.ne.2 ch.mem.1 ch.mem.2 ch.mon.2 eisenstein_lambert_series trivial_type_class main_bounded_result.2 hρ γ hγ v ratio_le_sum_cross

end derivation_approximation_framework.valuation_approximation_main
