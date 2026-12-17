import Proofs.algebraic_height_bounds
import Proofs.hilbert_irreducibility
import Proofs.eval_ring_hom_axioms
import Proofs.aeval_algebraic_dependence
import Proofs.computable_relation_closure
import Proofs.transcendence_basis_relation
import Proofs.mv_poly_aeval_nonvanishing
import Proofs.recursively_enumerable_predicates
import Proofs.derivation_transfer_valuation
import Proofs.hensel_power_series_lift
import Proofs.finset_map_decomposition
import Proofs.wronskian_tensor_eval
import Proofs.witness_evaluation_soundness
import Proofs.homogenization_kernel_map
import Proofs.iterate_sequence_computability
import Proofs.free_lattice_cover_prop
import Proofs.computable_predicate_class
import Proofs.arithmetically_definable_triple
import Proofs.polynomial_eval_coercion
import Proofs.computable_bound_chain
import Proofs.signed_list_valuation
import Proofs.poly_coefficient_norms

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open V.extended_scheme_height_properties V.algebraic_independence_bounding

theorem computable_polynomial_axioms_holds : computable_polynomial_axioms := eval_ring_hom_computable_relation_implies_polynomial_axioms main_theorem_eval_ring_homomorphism computability_namespace_instance

theorem arithmetically_definable_relation_axioms_holds : arithmetically_definable_relation_axioms := computable_namespace_instance_computable_polynomial_axioms_and_schanuel main_theorem_eval_ring_homomorphism computable_polynomial_axioms_holds

theorem recursion_scheme_axioms_holds : recursion_scheme_axioms := computable_predicate_class_instance main_theorem_eval_ring_homomorphism computable_polynomial_axioms_holds arithmetically_definable_relation_axioms_holds

theorem auxiliary_height_bound_computable_polynomial_axioms_and_schanuel.mono {G G' : ℕ → ℕ} (h : auxiliary_height_bound_computable_polynomial_axioms_and_schanuel G) (le : ∀ g, G g ≤ G' g) : auxiliary_height_bound_computable_polynomial_axioms_and_schanuel G' :=
  fun g P T m f a b c d e i j k l F _ _ y s => (h g P T m f a b c d e i j k l F y s).imp
    (Exists.imp fun H p => ⟨p.1, (bounded_poly_closure_properties_holds _ Unit _ _ H H).1 (le g) p.2.1, p.2.2⟩) fun p =>
      p.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le _))
        (add_nonneg zero_le_one ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)))

theorem main_result_with_ackermann {k : ℕ} (bound : auxiliary_height_bound_computable_polynomial_axioms_and_schanuel fun g => ack k (g + 5)) (log : property_v_pair_membership)
    (basis : property_v_derivations_basis_kahler_differential_scheme_theory_2) (triple_from_pair : property_v_evaluation_determinant) (model : differential_form_localization_property) : computable_fin_encoding :=
  have dual := implies_derivations_existence_computable_polynomial_axioms_and_schanuel main_theorem_eval_ring_homomorphism basis
  have clear := implies_to_hilbert_criterion main_theorem_eval_ring_homomorphism
  main_result_module ⟨_, computable₂_ack.comp (.const k) (Primrec.nat_add.comp .id (.const 5)).to_comp,
      fun _ _ h => ack_mono_right k (Nat.add_le_add_right h 5), bound⟩ bounded_poly_closure_properties_holds computability_namespace_instance
    (implication_prop_f_holds main_theorem_eval_ring_homomorphism bounded_poly_closure_properties_holds computable_polynomial_axioms_holds computability_namespace_instance) singleton_case_linear_bound_holds
    (main_prop_implication_g main_theorem_eval_ring_homomorphism bounded_poly_closure_properties_holds computable_polynomial_axioms_holds computability_namespace_instance arithmetically_definable_relation_axioms_holds recursion_scheme_axioms_holds clear
      (instance_computable_polynomial_axioms_and_schanuel_3 main_theorem_eval_ring_homomorphism computable_polynomial_axioms_holds computability_namespace_instance arithmetically_definable_relation_axioms_holds recursion_scheme_axioms_holds clear)
      (main_result_computable_polynomial_axioms_and_schanuel computable_polynomial_axioms_holds arithmetically_definable_relation_axioms_holds recursion_scheme_axioms_holds)
      (implication_chain_to_computable_bound_holds main_theorem_eval_ring_homomorphism bounded_poly_closure_properties_holds computable_polynomial_axioms_holds log dual)
      (implication_chain_prop_holds_computable_polynomial_axioms_and_schanuel main_theorem_eval_ring_homomorphism dual (prime_condition_prop_holds triple_from_pair model))
      (opaque_implication_theorem main_theorem_eval_ring_homomorphism) (main_theorem_3 main_theorem_eval_ring_homomorphism))

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
