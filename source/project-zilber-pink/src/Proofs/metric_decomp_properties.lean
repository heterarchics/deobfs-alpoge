import Proofs.holomorphic_domain_equivalence
import Proofs.growth_bound_predicates_2
import Proofs.lattice_point_approximation
import Proofs.convergence_rate_lipschitz
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open MeasureTheory Metric
section
variable (D : data_bundle_almost_complex_lattice_automorphic)
end
def bounded_existence_property_matrix_determinant_diophantine_approximation (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate) (P : ℕ → data_bundle_almost_complex_lattice_automorphic → Prop) : Prop := ∀ n, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (Sₜ)) term_lkhxgh fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => 0 < c ∧ ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → P c D
def metric_dominations_property : Prop := bounded_existence_property_matrix_determinant_diophantine_approximation (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < t_pow_r_eq D x y ∧ t_pow_r_eq D x y * (1 + coercion_difference D y x / c) ≤ 1 ∧
  1 ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ c ∧ (∀ v, evaluation_norm_bound D x v ≤ (1 + √(coercion_difference D y x)) ^ c * evaluation_norm_bound D y v) ∧
  (∀ T : ℝ, (∀ v, evaluation_norm_bound D x v ≤ T * evaluation_norm_bound D y v) → 0 ≤ T → coercion_difference D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (coercion_difference D y x) ∧ evaluation_norm_bound D y y ≤ c ∧
  ∀ v w, evaluation_norm_bound D y (ad D.L ℝ v *ᵥ w) ≤ evaluation_norm_bound D y v * evaluation_norm_bound D y w ∧ (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ w) ^ 2 ≤ evaluation_norm_bound D y v * evaluation_norm_bound D y w
theorem metric_dominations_property.exists_witness_bounded_search_witness : metric_dominations_property  → ackermann_growth_bounds_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance metric_dominations_property.coe : Coe (metric_dominations_property ) (ackermann_growth_bounds_3 ) := ⟨metric_dominations_property.exists_witness_bounded_search_witness⟩
def decomposition_property_matrix_determinant_diophantine_approximation : Prop := bounded_existence_property_matrix_determinant_diophantine_approximation (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D => ∀ t y, structure_involution_properties D t y → ∃ d ≤ derivation_as_end D, (t = 1 → d = derivation_as_end D) ∧ ∃ β χ, matrix_inverse_data c D t y (d := d) β χ
theorem decomposition_property_matrix_determinant_diophantine_approximation.exists_witness_bounded_search_witness : decomposition_property_matrix_determinant_diophantine_approximation  → self_referential_bounded_existence_a  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance decomposition_property_matrix_determinant_diophantine_approximation.coe : Coe (decomposition_property_matrix_determinant_diophantine_approximation ) (self_referential_bounded_existence_a ) := ⟨decomposition_property_matrix_determinant_diophantine_approximation.exists_witness_bounded_search_witness⟩
def combined_conditions_1 : Prop := domain_regular_axiom → metric_dominations_property → decomposition_property_matrix_determinant_diophantine_approximation → convergence_rate_prop
def sum_bound_property : Prop := bounded_existence_property_matrix_determinant_diophantine_approximation (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 16)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (vec_2 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ coercion_difference D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ coercion_difference D y y') →
    ∑ y ∈ s, √(t_pow_r_eq D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem sum_bound_property.exists_witness_bounded_search_witness : sum_bound_property  → sum_decay_bound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance sum_bound_property.coe : Coe (sum_bound_property ) (sum_decay_bound ) := ⟨sum_bound_property.exists_witness_bounded_search_witness⟩
def combined_conditions_2 : Prop := domain_regular_axiom → metric_dominations_property → packing_bound → sum_bound_property
def polynomial_bound_property_matrix_determinant_diophantine_approximation_2 : Prop := generic_parametric_bound_scheme (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X => ∀ (M Z : ℕ) y, section_data D Z y → (∃ P : gl_int D.n, ∀ i, evaluation_norm_bound D y (int_to_rat_coe (cast_vec_int_to_rat (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.tag_of M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * coercion_difference D y (multiplicative_action_instance γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + coercion_difference D y (multiplicative_action_instance γ y)) ^ c
theorem polynomial_bound_property_matrix_determinant_diophantine_approximation_2.exists_witness_bounded_search_witness : polynomial_bound_property_matrix_determinant_diophantine_approximation_2  → spectral_and_orbit_bound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance polynomial_bound_property_matrix_determinant_diophantine_approximation_2.coe : Coe (polynomial_bound_property_matrix_determinant_diophantine_approximation_2 ) (spectral_and_orbit_bound ) := ⟨polynomial_bound_property_matrix_determinant_diophantine_approximation_2.exists_witness_bounded_search_witness⟩
def conjunction_of_five_props : Prop := domain_regular_axiom → metric_dominations_property → sum_bound_property → polynomial_bound_property_matrix_determinant_diophantine_approximation_2 → hypothesis_complex_holomorphic_approximation
def field_adjoin_bound_condition_matrix_determinant_diophantine_approximation : Prop := generic_parametric_bound_scheme (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X => IsField (Algebra.adjoin ℚ (commutant_of_lie_element D)) ∧ ∃ S : Set (sq_matrix D.n ℤ),
  (Submodule.span ℚ (frobenius_lift_framework.map_int_to_rat '' S) : Set (sq_matrix D.n ℚ)) = commutant_of_lie_element D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    evaluation_norm_bound D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * evaluation_norm_bound D y v
theorem field_adjoin_bound_condition_matrix_determinant_diophantine_approximation.exists_witness_bounded_search_witness : field_adjoin_bound_condition_matrix_determinant_diophantine_approximation  → field_adjoin_span_bound_property  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance field_adjoin_bound_condition_matrix_determinant_diophantine_approximation.coe : Coe (field_adjoin_bound_condition_matrix_determinant_diophantine_approximation ) (field_adjoin_span_bound_property ) := ⟨field_adjoin_bound_condition_matrix_determinant_diophantine_approximation.exists_witness_bounded_search_witness⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
