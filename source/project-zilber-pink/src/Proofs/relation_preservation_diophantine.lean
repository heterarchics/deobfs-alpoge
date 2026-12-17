import Proofs.special_set_lift
import Proofs.bounded_complex_properties

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open almost_complex_lattice_automorphic automorphic_transfer_framework MvPolynomial
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure fast_growing_extends_ackermann iterate_99 one_le_pow_2 vanishing_ideal_cone_geometry)
open good_triples_height (is_compatible_galois_descent_and_valuation_bounds)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

def e7_structure {S S' : diophantine_approximation_structure_automorphic_transfer_framework} (R : S.projection_pair_data S') (ρ : ℂ) (b : ℕ) : Prop := ∀ p p' u u' x x', R.R p p' → valid_params_probabilistic_independence_bounds (S.θ p) u → valid_params_probabilistic_independence_bounds (S'.θ p') u' →
  (∀ f : MvPolynomial (Unit ⊕ S.κ ⊕ S'.κ) ℤ, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.integer_matrix_properties f b (2 ^ b) → aeval (Sum.elim (fun _ => ρ) (Sum.elim u u')) f = 0 →
    aeval (Sum.elim (fun _ => ρ) (Sum.elim x x')) f = 0) → (∀ i, u i ≠ 0 → x i ≠ 0) → (∀ i, u' i ≠ 0 → x' i ≠ 0) →
    ∃ T T', R.R T T' ∧ valid_params_probabilistic_independence_bounds (S.θ T) x ∧ valid_params_probabilistic_independence_bounds (S'.θ T') x'
def main_conjunction_property_diophantine_approximation_bounds_8 : Prop := ∀ b, growth_param_conditions b → ∃ ρ : ℂ, is_compatible_galois_descent_and_valuation_bounds (fun _ : Unit => ρ) (A 20 b) (A 20 b) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ x, vanishing_ideal_cone_geometry b x → σ x = x) ∧
  ∀ (S S' : diophantine_approximation_structure_automorphic_transfer_framework) (R : S.projection_pair_data S'), Fintype.card S.κ ≤ b → Fintype.card S'.κ ≤ b → auxiliary_structure_analytic_functions_and_graded_rings R b → e7_structure R ρ (A 20 b)
def main_property_implication_diophantine_approximation_bounds_8 : Prop := fast_growing_bounds_algebraic.K.lie_ideal_nerette_bound → fast_growing_bounds_algebraic.K.bounded_set_finiteness → main_conjunction_property_diophantine_approximation_bounds_8
structure sc_extended_class (F : ℕ → ℕ) (S : zeta_measure_structure) : Prop where
  to_onnf_abbrev : fast_growing_extends_ackermann F
  implies_E : ∀ D, fast_growing_bounds_algebraic.is_constructible_curve (S.C D)
  nm : fast_growing_bounds_algebraic.uniform_filtration_lift_structure F S
  red : fast_growing_bounds_algebraic.self_referential_property F
  cast_to_complex : fast_growing_bounds_algebraic.function_property F
  modular_form_norm_estimates : almost_complex_lattice_automorphic.bounded_N_property S
  from_y : basis_extension_statement F
def large_k_property_instances (X Y : (ℕ → ℕ) → zeta_measure_structure → Prop) : Prop := ∀ F S, sc_extended_class F S → X F S → Y (iterate_99 F) S
def final_conclusion_conjunction : Prop := large_k_property_instances analytic_continuation_at_level_six dimensional_cardinality_bound
def cocycle_vanishing_hypotheses : Prop := large_k_property_instances analytic_continuation_at_level_six main_statement_finite_dimensional
def prop_c_via_conjunction_transfer : Prop := large_k_property_instances (fun F S => analytic_continuation_at_level_six F S ∧ main_statement_finite_dimensional F S) condition_8_existence_of_approximant
def prop_d_via_conjunction_transfer : Prop := large_k_property_instances condition_8_existence_of_approximant fun F S => good_matrix_product_closure F S ∧ transfer_property_matrix_determinant_diophantine_approximation F S
def prop_e_universal_implication : Prop := ∀ F S, sc_extended_class F S → main_bessel_function_bound F S → height_growth_for_collection F S → two_point_dichotomy_statement (one_le_pow_2 (iterate_99 F)) S
def prop_f_combined_conditions_transfer : Prop := large_k_property_instances (fun F S => good_matrix_product_closure F S ∧ dimensional_cardinality_bound F S ∧ main_bessel_function_bound F S ∧ height_growth_for_collection F S ∧ two_point_dichotomy_statement F S) fun F S => main_statement_part2 F S ∧ final_estimate F S
def prop_g_combined_conditions_transfer : Prop := large_k_property_instances (fun F S => condition_8_existence_of_approximant F S ∧ good_matrix_product_closure F S ∧ transfer_property_matrix_determinant_diophantine_approximation F S ∧ main_statement_part2 F S) condition_9_property_diophantine_approximation_bounds_8_2
def prop_h_long_implication_chain : Prop := embedding_existence_property → auxiliary_growth_bound_statement → good_triples_height.transfer_from_height_to_finiteness → ∀ F S, sc_extended_class F S → transfer_property_matrix_determinant_diophantine_approximation F S → dimensional_cardinality_bound F S → main_statement_finite_dimensional F S → final_estimate F S → condition_9_property_diophantine_approximation_bounds_8_2 F S → instantiated_finiteness_property (one_le_pow_2 (one_le_pow_2 (iterate_99 F))) S
end diophantine_approximation_bounds_7
