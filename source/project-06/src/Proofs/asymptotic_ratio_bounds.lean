import Proofs.asymptotic_prop_conditions
import Proofs.tor_scaling_bound

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski

theorem asymptotic_ratio_from_step_bounds (comm : prop_condition_on_n_up) (step_bound_transfer : prop_condition_on_n_addition_universally_quantified) (submodule_family_from_aux : smul_limit_convergence) : asymptotic_ratio_def := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t lift_family_to N N' hc h_main_bound_3 hunif h_nu_in_lattice h_det_nonzero term_dtouxi h_second_component_6
  obtain ⟨c', hc'⟩ := submodule_family_from_aux p W Dg S U lam m hU hI ok o ho ι c lift_family_to N' hc h_main_bound_3 hunif term_dtouxi h_second_component_6
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' h_nu_in_lattice h_det_nonzero term_dtouxi h_second_component_6
  have hk := step_bound_transfer p W Dg S U lam m hU hI ok o ho ι c lift_family_to N N' hc h_main_bound_3 hunif h_nu_in_lattice h_det_nonzero term_dtouxi h_second_component_6
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t⁻¹ = (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)⁻¹ := by simp [inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2]
  rw [e]
  exact torus_twist_bound.tor_scaling_bound (Fact.out : p.Prime).ne_zero hC hk hD (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
