import Proofs.ackermann_growth_step
import Proofs.alg_indep_monomials
import Proofs.valuation_subring_transcendence
import Proofs.wronskian_valuation_transcendence
import Proofs.homogeneous_poly_scaling
import Proofs.swap_zero_linear_map
import Proofs.transcendental_element_properties
import Proofs.birational_geometry_cone_bound
import Proofs.transcendence_basis_relation
import Proofs.signed_list_valuation
import Proofs.transcendence_basis_algebra
import Proofs.kahler_differential_derivations
import Proofs.transcendence_basis_descent

namespace bounded_height_framework.transcendence_schanuel

open V.extended_scheme_height_properties

theorem malle_conjecture_full_conclusion (h : height_data_structure_ultrafilter_limit_independence fun n => 2 ^ 2 ^ (n + 12)) : height_bound_ackermann_19_transcendence_schanuel ∧ schneider_transcendence_height ∧ main_multivariable_approximation := by
  have sigma_tendsto_at_top := main_result_24 main_result_74
  obtain ⟨field, point, hyp⟩ := prodLift_x algebraic_independence_derivations.bounded_degree_algebraic_independence_assertion (le_refl 16)
    (wronskian_growth_implies_bound_instance _ (fun _ => Nat.two_pow_pos _) h)
    (swap_zero_linear_maps opaque_transcendence_basis_descent main_multivariable_approximation.cone_bound_implication_chain.homogeneous_polynomial_ideal_implication_holds sigma_tendsto_at_top)
  exact ⟨fun g M r e B X hd hX ne gen => field g M r B _ X hd hX ne fun n₀ =>
      homogeneous_case_parametrization_implication sigma_tendsto_at_top M r e X B n₀ (fun j => (hd.2.1 j).1) gen,
    fun g M r e B hd F _ _ y hy ne => (point g M r B _ hd F y hy ne).imp_right fun ⟨X, a, b, c, d, no⟩ =>
      ⟨X, a, b, c, d, fun gen => no (homogeneous_case_parametrization_implication sigma_tendsto_at_top M r e X B a (fun j => (hd.2.1 j).1) gen)⟩, hyp⟩

theorem dual_basis_proposition : computable_polynomial_axioms_and_schanuel.derivations_existence_statement :=
  computable_polynomial_axioms_and_schanuel.proves main_theorem_eval_ring_homomorphism property_v_derivations_basis_kahler_differential_scheme_theory_3

theorem good_pair_to_element : full_equivalence_data := lift_preserves_bounded_linear_property_transcendence_schanuel dual_basis_proposition

end bounded_height_framework.transcendence_schanuel
