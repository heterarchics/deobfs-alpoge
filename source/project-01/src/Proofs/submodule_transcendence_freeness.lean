import Proofs.theta_abelian_heights_2
import Proofs.lattice_basis_torsion
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.fin (hul : theta_abelian_variety_heights.submodule_lattice_property) : theta_abelian_variety_heights.exists_torsion_bound := by
  intro g I G _ _ e Λ u H ϑ y f
  obtain ⟨c, proper_subgroup_existence⟩ := theta_abelian_variety_heights.P.expressible_with_equality_constraint.both f.base.lattice_span.1 f.base.lattice_span.2 f.base.mvpoly_eq_sum_monomials_from_support f.base.ker f.base.tor
  refine ⟨fun R hR => ⟨fun K large_bound_formula two => ?_, fun l integral_operator_analytic => ?_⟩, ?_⟩
  · obtain ⟨U, N, theta_nonvanishing_bound, hU, h⟩ := hul g G e Λ u f.base I H y K ⟨ϑ, f.fin_measurable, f.ne, f.val⟩
    exact proper_subgroup_existence K U N theta_nonvanishing_bound hU (fun z a m => ⟨fun p => large_bound_formula ((h z a m).1 p), (h z a m).2⟩) two
  · rw [c l integral_operator_analytic.ne']
    exact Nat.cast_le.2 (Nat.pow_le_pow_right integral_operator_analytic hR)
  · rw [c 2 two_ne_zero, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
