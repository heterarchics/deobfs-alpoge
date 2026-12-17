import Proofs.bounded_degree_implications
import Proofs.valuation_separation_transfer
set_option autoImplicit false
namespace transcendence_main_conjectures.zariski_covering_trans.Y
open MvPolynomial Set IntermediateField GT derivation_approximation_framework
theorem opaque_theorem_in_namespace_Y (monomial_weight : derivation_approximation_framework.valuation_subring_existence_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (descend_2 : derivation_approximation_framework.height_property_simplified_transfer) (linear_form_in_pi_rho : derivation_approximation_framework.valuation_ring_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.Y.specialization_preservation_bounded_degree_implications := by
  intro k F L _ _ _ _ _ _ _ _ F' L' π σ _ _ _ _ _ _ R η p w w' h_intro_76 h_le_3 le h_le h_independent_2 independent_2 alg_indep_hyp derivation_int_unique h_intro_var_40 fin_n_vector hd gt
  letI : Algebra k L' := ((algebraMap F' L').comp (algebraMap k F')).toAlgebra
  haveI : IsScalarTower k F' L' := .of_algebraMap_eq fun _ => rfl
  have h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0 := fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))
  obtain ⟨Y, hY⟩ := valuation_transcendence_adjoin_properties.basis_repr_decomposition p h_le_3
  by_cases e : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0
  · exact transcendence_basis_equality sub descend_2 h_le_3 h0 h_le h_independent_2 independent_2 alg_indep_hyp derivation_int_unique h_intro_var_40 fin_n_vector hd gt hY e
  · push_neg at e
    exact transcendence_basis_nonzero_aeval monomial_weight valuation_extension_property_instance sub descend_2 linear_form_in_pi_rho h_intro_76 h_le_3 h0 h_le h_independent_2 independent_2 alg_indep_hyp derivation_int_unique h_intro_var_40 fin_n_vector hd gt hY e
end transcendence_main_conjectures.zariski_covering_trans.Y
