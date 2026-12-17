import Proofs.good_point_height_bounds
import Proofs.multi_point_approximation
import Proofs.algebraic_element_closure

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework Real

def function_growth_bounds (a b : ℕ) : ℕ := (b + 2) ^ 2 ^ (10 ^ 5 * (a + 1))
def depth (g : ℕ) : ℕ := sub_fin_succ 2 (10 ^ 24 * (g + 2) ^ 2)
def size_bound_transcendence_degree_height_bounds (g : ℕ) : ℕ := size (depth g + threshold_power (g + 1) 2)
def fiber_card (g : ℕ) : ℕ := 2 ^ (size_bound_transcendence_degree_height_bounds g + 1)
def positive_bound (g : ℕ) : ℕ+ := lift_scale_factor 1 (size (fiber_card g + threshold_power (fiber_card g) 4))
def triple_bound_transcendence_degree_height_bounds (g : ℕ) : ℕ := sub_fin_succ 3 (10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] (g + 1) (size_bound_transcendence_degree_height_bounds g) + 1) ^ 5)

def polynomial_growth_claim : Prop := has_nat_size.inverse_and_integer_relation_preservation fun g => (g + 2) ^ 200
def transcendence_basis_bound : Prop := ∀ (a : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  IsTranscendenceBasis ℚ z → n ≤ a → closure_properties_transcendence_degree_height_bounds a (function_growth_bounds a) z
def iterated_transcendence_bound : Prop := ∀ a i, 0 < i → admissible_growth a (function_growth_bounds a)^[i]
def size_growth_bounds : Prop := ∀ g, let G := (function_growth_bounds (g + 1))^[99 ^ 9 * (2 * (g + 1) + 1)]
  G^[(2 * G (G g) + 1) * G g] g ≤ size (depth g)
def specialization_ring_hom_algebraic_independence : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F),
  gen x = ⊤ → zero_preserving_map x y → ∃ z : pointed_stalk_hom K F, (∀ b, x b ∈ z.A) ∧ z.val ∘ x = y ∧ height_bound_framework_2.is_closed_under_inverse z ∧
    Subfield.closure (z.A : Set K) = ⊤
def error_bound_compatibility_transcendence_degree_height_bounds : Prop := ∀ e err, germ_height_bound_main e err → approximation_on_positive_measure_set (fun g => size (depth g)) positive_bound
  (fun g d => e (g + 1) (size_bound_transcendence_degree_height_bounds g) d + size (fiber_card g + 1)) fun g => err (g + 1) (size_bound_transcendence_degree_height_bounds g)
def hydra_growth_complexity_bounds : Prop := ∀ g d, let c := size (depth g) * (size (fiber_card g + 1) + Nat.log 2 (positive_bound g) + 3)
  c * triple_bound_transcendence_degree_height_bounds g ≤ functor_natural_number_computation g ∧ c * error_schedule_ab (g + 1 + d) (size_bound_transcendence_degree_height_bounds g) ≤ functor_natural_number_computation (g + d) ∧
    4 * g + 2 ≤ size (depth g) ∧ functor_natural_number_computation ((g + 2) ^ 2) ≤ func_g_fourth g

def main_theorem_chain_transcendence_degree_height_bounds : Prop := has_nat_size.coefficient_norm_option_reindexing → has_nat_size.algebraic_element_minimal_polynomial_bounded_complexity_framework → has_nat_size.charpoly_degree_bound_bounded_complexity_framework → has_nat_size.algebraic_sum_product_matrix →
  has_nat_size.algebraic_division_closure → polynomial_growth_claim
def size_growth_decomposition_conditions : Prop := germ_transcendence_height → transcendence_basis_bound
def main_theorem_chain_3_transcendence_degree_height_bounds : Prop := four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → polynomial_growth_claim → transcendence_basis_bound → parametrized_height_bounds.log_height_bounds_2 (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] →
  height_bound_from_witness (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] → iterated_transcendence_bound
def size_depth_complexity_upper_bounds : Prop := four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → hydra_growth_complexity_bounds
def depth_size_tower_bounds : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_adjoin_propagation → height_bound_roth_theorem.ghost_map_span_estimate → transcendence_degree_height_bounds.finite_solution_bound → specialization_ring_hom_algebraic_independence →
  error_bound_compatibility_transcendence_degree_height_bounds
def complexity_error_bound_estimates : Prop := hydra_growth_complexity_bounds →
  let e := fun g _ : ℕ => triple_bound_transcendence_degree_height_bounds g + size (fiber_card g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => triple_bound_transcendence_degree_height_bounds g * (d * (1 + log d) ^ triple_bound_transcendence_degree_height_bounds g + L) + d
  ((approximation_teichmuller e fun g m d L => m * err g d L / d + (4 * g + 2) * log (positive_bound g : ℕ) + 1) → error_bound_with_degree_bound_transcendence_degree_height_bounds_2) ∧
    ((height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (positive_bound g : ℕ) + 1)) → error_bound_variant) ∧
    ((main_error_bound_statement_transcendence_degree_height_bounds (fun g _ => functor_natural_number_computation ((g + 2) ^ 2)) fun g d L => error_bound_formula (functor_natural_number_computation ((g + 2) ^ 2)) d L) →
      error_bound_with_alternate_degree)
def parametric_bound_transfer : Prop := hydra_growth_complexity_bounds →
  let e := fun g d : ℕ => error_schedule_ab (g + 1 + d) (size_bound_transcendence_degree_height_bounds g) + size (fiber_card g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => L + error_schedule_ab (g + 1 + d) (size_bound_transcendence_degree_height_bounds g)
  ((approximation_teichmuller e fun g m d L => m * err g d L / d + (4 * g + 2) * log (positive_bound g : ℕ) + 1) → error_bound_conclusion_a_transcendence_degree_height_bounds_3) ∧
    ((height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (positive_bound g : ℕ) + 1)) → error_bound_conclusion_b_transcendence_degree_height_bounds_3) ∧
    ((main_error_bound_statement_transcendence_degree_height_bounds (fun g => shifted_bound_function_algebraic_independence_bounding functor_natural_number_computation ((g + 2) ^ 2)) fun g d L =>
      functor_natural_number_computation ((g + 2) ^ 2) * (L / d) + functor_natural_number_computation ((g + 2) ^ 2 + d)) → error_bound_with_additive_error_transcendence_degree_height_bounds_3)

end bounded_height_framework.transcendence_degree_height_bounds
