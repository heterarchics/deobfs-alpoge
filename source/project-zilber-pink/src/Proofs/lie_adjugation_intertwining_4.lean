import Proofs.modular_forms_vanishing
import Proofs.bounded_field_degree_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix Complex MvPolynomial
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling Eqv)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero embedding_data_automorphic_transfer_framework bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition map_ofReal_formula)
open E (vector_field_and_frame_conditions transfer_relation_at_N root_data_structure domain_transfer_to)
open transfer_structure_congruence (bounded_rational_submodule)
variable (S : zeta_measure_structure)
def diophantine_approximation_property_lie_adjugation_intertwining : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ y U (B M : ℕ), D.good_sequence_properties U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → schmidt_subspace_conditions D (D.tag_of M) U y ((B + M + 2) ^ c)
def multivariate_polynomial_vanishing_lie_adjugation_intertwining : Prop := ∀ D, exists_good_decomposition_basis_existence_decomposition D → fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.bounded_field_degree_framework.good_point_structure_analytic_rigidity_jet_transfer S D).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D)) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.product_height V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  D.compatible_tau_lie V y → D.valuation_divisibility_property_bounded_integer_matrix_constructions V B' → D.Hom D δ → is_clearable_by_scaling N δ → schmidt_subspace_conditions D (D.tag_of (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions X (P.coeff μ)) ∧ ∀ x ∈ D.shifted_set V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (integrality_conditions_main δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (matrix_quadratic_form_bounds.F.proportional_entries_from ((S.C D).θ 3) i₀ x)
      (matrix_quadratic_form_bounds.F.proportional_entries_from ((S.C D).θ 3) i₁ (integrality_conditions_main δ x))) (q i)) P = 0
end almost_complex_lattice_automorphic.lie_adjugation_intertwining
