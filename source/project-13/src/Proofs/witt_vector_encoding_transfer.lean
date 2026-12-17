import Proofs.witt_vector_decomposition_2
import Proofs.approximation_distance_conv
import Proofs.witt_vector_torsion_scalar
import Proofs.eigenvalue_fixed_points
import Proofs.witt_vector_weight_map
import Proofs.witt_vector_fundamentals
import Proofs.witt_vector_coefficients_2
import Proofs.witt_vector_equivariance
import Proofs.unipotent_linear_equiv
import Proofs.witt_vector_coefficient_maps
import Proofs.witt_vector_submodule_action
import Proofs.ghost_component_witt
import Proofs.witt_vector_functional_properties
import Proofs.teichmuller_matrix_approximation
import Proofs.witt_vector_teichmuller_2
import Proofs.measure_approximation_witt
import Proofs.witt_vector_elementary_matrix
import Proofs.transvection_decomposition
import Proofs.witt_vector_elem_matrix
import Proofs.indicator_unimodular_kernel
import Proofs.teichmuller_approximation_congruence
import Proofs.witt_vector_frobenius_7

namespace bounded_height_framework.algebraic_number_theory_minkowski
open full_conditions_bundle full_conditions_bundle.main_theorems_and_valuation_conditions

theorem transfer_nonempty_to_line_bundle_holds : transfer_nonempty_to_line_bundle :=
  main_theorem_witt_vector_advanced_properties teichmuller_approximation_in_p_adic_completion main_result_witt_vector_advanced_properties restatement_of_valuation_identity over_closure_under_limit_witt_vector_advanced_properties_2 digits_property_holds witt_vector_equivalence point_shift_from_initial_sequence witt_vector_addition_is_group_hom
      witt_vector_multiplication_is_group_hom
    statement_witt_vector_advanced_properties instance_witt_vector_advanced_properties_2 alias_eigenvalue_fixed_point closure_under_operations_main_theorem

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski
open full_conditions_bundle full_conditions_bundle.main_theorems_and_valuation_conditions

theorem line_equivariance_under_homomorphism_algebraic_number_theory_minkowski_2 : line_equivariance_under_homomorphism_algebraic_number_theory_minkowski_3 :=
  main_existence_under_fourteen_hypotheses line_point_additivity_holds opaque_exists_straight_line witt_vector_operator_preserves_vanishing_and_scaling eigenvalue_existence_for_embedding_holds instance_witt_vector_advanced_properties_3 trivial_consequence
      (basis_decomposition_implies_existence_witt_vector_advanced_properties_3 teichmuller_approximation_in_p_adic_completion)
    second_main_statement equivariance_under_transformed_point_witt_vector_advanced_properties_2 inductive_step_property_holds_witt_vector_fundamentals is_witt_vector_advanced_properties additive_stabilizing_action_exists cancellation_in_eigenspace_sum_witt_vector_advanced_properties_2

end bounded_height_framework.algebraic_number_theory_minkowski

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski

theorem main_implication_chain_witt_vector_fundamentals_4 : main_implication_chain_algebraic_number_theory_minkowski_6 :=
  ghost_component_main_result_concludes existence_implication_prop_instance modular_system_solvability_result line_action_compatibility_move_exists main_result main_result_20 scalar_compatibility_holds matrix_linear_combination_prop_result
      det_matrix_product_rule_holds assembled_witt_vector_fundamentals_2
    witt_teichmuller_section_determinant_twist_result assembled_witt_vector_fundamentals_3 row_operation_invariance_holds assembled_witt_vector_fundamentals_4 inductive_step_property_holds_witt_vector_fundamentals character_sum_invariance_under_twist

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

namespace bounded_height_framework.algebraic_number_theory_minkowski

theorem matrix_and_xi_implication_algebraic_number_theory_minkowski_2 : matrix_and_xi_implication_algebraic_number_theory_minkowski_3 :=
  full_conditions_bundle.pair_nonvanishing_indexed_family.witt_vector_congruence_main full_conditions_bundle.pair_nonvanishing_indexed_family.trivial_proposition_holds_witt_vector_teichmuller_main_properties full_conditions_bundle.pair_nonvanishing_indexed_family.congruence_property_instance
    full_conditions_bundle.pair_nonvanishing_indexed_family.scalar_property_instance full_conditions_bundle.pair_nonvanishing_indexed_family.diagonal_teichmuller_approximation_top_level
        full_conditions_bundle.pair_nonvanishing_indexed_family.special_linear_approximation_implies_base_hypothesis

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski
open full_conditions_bundle.pair_nonvanishing_indexed_family

theorem xi_property_implies_encoding : xi_property_implies :=
  full_matrix_property_implies_congruence witt_vector_congruence_property_holds_unconditionally witt_vector_teichmuller_main_result valuation_subring_transfer_conditions witt_vector_main_result_instance_witt_vector_teichmuller_main_properties left_inverse_property_main_result witt_vector_teichmuller_diagonal_main_result row_update_property_holds
      main_theorem_8 witt_vector_ghost_component_property_holds
    instance_witt_vector_teichmuller_main_properties full_row_operation_invariance_main_result

end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski
open full_conditions_bundle full_conditions_bundle.pair_nonvanishing_indexed_family

theorem p_adic_encoding_transfer_property : bounded_ratio_implication_algebraic_number_theory_minkowski :=
  digit_reduction_to teichmuller_approximation_in_p_adic_completion approximation_error_bound_witt_vector_fundamentals_4 strong_bounded_distance_condition_witt_vector_teichmuller_main_properties_2 conditional_transfer_property_main lipschitz_encoding_implication

end bounded_height_framework.algebraic_number_theory_minkowski

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace xi_zeta_witt_vector_nonvanishing
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

theorem linear_combination_zeta_preservation {A : Type} [Fintype A] [DecidableEq A] {Z : A → product_finite_type → ZMod (p ^ n)}
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    uniform_random_variable fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact morphism_evaluation_at_points.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f hf)

theorem identity_matrix_nonvanishing : matrix_submodule_retraction (1 : Matrix Unit Unit (witt_vector_over_Zp p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

section Rule
variable [NeZero p] {ζ : greedy_basis_inductive W n} {ξ : morphism_family_type W n} {κ : ℝ}

theorem linear_combination_zeta_eq (F : good_morphism_structure ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → product_finite_type → ZMod (p ^ n)}
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : witt_vector_over_Zp p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d morphism_evaluation_at_points (linear_combination_zeta_preservation morphism_evaluation_at_points L ha) identity_matrix_nonvanishing
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (linear_combination_zeta_preservation morphism_evaluation_at_points L ha)] at h
  rw [h]
  rfl

end Rule

theorem p_adic_limit_unique (lim : p_adic_separation_and_convergence) {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : cauchy_seq_witt_vector p x y) (hx' : cauchy_seq_witt_vector p x' y')
    (of_target : ∃ C : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := of_target
  obtain ⟨c', hc'⟩ := hx'
  have hy' : cauchy_seq_witt_vector p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

end xi_zeta_witt_vector_nonvanishing

end bounded_height_framework.algebraic_number_theory_minkowski

end

end
