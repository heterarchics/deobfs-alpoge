import Proofs.descent_approximation_framework
import Proofs.growth_bound_predicates_2
import Proofs.lattice_point_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Matrix Complex
open W hiding universal_tuple_predicate exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open matrix_determinant_diophantine_approximation hiding joint_property_prop subring_sup_etale_patching existence_of_galois_span_family linear_independence_span_bound goal_g transfer_of_structure_between_domains
open scoped Classical
def growth_bound_condition_descent_approximation_framework : Prop := iterative_approximation_simplified (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 48)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, nondegenerate_shift D (D.tag_of 3) k₀ u₀ ∧ (∀ y ∈ D.X, p_adic_norm_formula D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, filtration_pair D Γ Y → morphism_data_spectral_diophantine_framework D B (t i) l → poly_degree_bound_structure D Γ l k f → (∃ C', ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (p_adic_norm_formula D k f '' symplectic_structure D (over_morphism_component_properties l)) C → ∃ y ∈ symplectic_structure D (over_morphism_component_properties l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * p_adic_norm_formula D (k₀ + k) (u₀ * f) y)
theorem growth_bound_condition_descent_approximation_framework.exists_witness_bounded_search_witness : growth_bound_condition_descent_approximation_framework  → bounded_growth_with_lub_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance growth_bound_condition_descent_approximation_framework.coe : Coe (growth_bound_condition_descent_approximation_framework ) (bounded_growth_with_lub_condition ) := ⟨growth_bound_condition_descent_approximation_framework.exists_witness_bounded_search_witness⟩
def def_descent_approximation_framework_2 : Prop := iterative_approximation_simplified (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 16)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X y t => growth_param_conditions D ∧ section_data D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, integrality_conditions_main (t i) v = -v) → v = 0) ∧
  ∀ i, D.matroid_isomorphism D (t i) ∧ t i * t i = 1 ∧ integrality_conditions_main (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (vec_2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, morphism_data_spectral_diophantine_framework D B (t i) l → D.matroid_isomorphism D l ∧ l * l = 1 ∧ denominators_bounded_by ((X + B + 2) ^ c) l
theorem def_descent_approximation_framework_2.exists_witness_bounded_search_witness : def_descent_approximation_framework_2  → involution_and_irreducible_submodule  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance def_descent_approximation_framework_2.coe : Coe (def_descent_approximation_framework_2 ) (involution_and_irreducible_submodule ) := ⟨def_descent_approximation_framework_2.exists_witness_bounded_search_witness⟩
def def_descent_approximation_framework_3 : Prop := generic_parametric_bound_scheme (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X => ∀ B α y T, D.matroid_isomorphism D α → denominators_bounded_by B α → uniformly_expressible_family D (over_morphism_component_properties α) ∧ D.matroid_isomorphism D α⁻¹ ∧ denominators_bounded_by ((X + B + 2) ^ c) α⁻¹ ∧
  (section_data D T y → section_data D ((X + B + T + 2) ^ c) (integrality_conditions_main α y)) ∧ (multiplicative_submultiplicative D T y → multiplicative_submultiplicative D ((X + B + T + 2) ^ c) (integrality_conditions_main α y)) ∧
    (B = 1 → denominators_bounded_by 1 α⁻¹ → (section_data D T y → section_data D T (integrality_conditions_main α y)) ∧ (multiplicative_submultiplicative D T y → multiplicative_submultiplicative D T (integrality_conditions_main α y)))
theorem def_descent_approximation_framework_3.exists_witness_bounded_search_witness : def_descent_approximation_framework_3  → unit_action_preservation  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance def_descent_approximation_framework_3.coe : Coe (def_descent_approximation_framework_3 ) (unit_action_preservation ) := ⟨def_descent_approximation_framework_3.exists_witness_bounded_search_witness⟩
end almost_complex_lattice_automorphic.descent_approximation_framework
