module
public import Proofs.probabilistic_independence_bounds_7
public import Proofs.schanuel_constants_filter
public import Proofs.rational_approximation_shadow

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.valuation_basis_data.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} (d : entropy_structure A) (n C₀ : ℕ)
def _root_.bounded_height_framework.valuation_basis_data.eventually_rational_approximation_property_probabilistic_independence_bounds_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.valuation_basis_data.good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (V : product_finite_type → ℤ), parameter_size_constraints_complexity_degree_bounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ good_element_condition_growth_sequence_moments 𝒮 (s.scaled_lambda a) (s.scaled_lambda a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.bounded_height_framework.valuation_basis_data.paired_orthogonality (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.valuation_basis_data.good_filter, ∀ 𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ almost_every_def (s.scaled_lambda a) fun p => ∃ yo, approx_condition_A (𝒮 p).T j (s.scaled_lambda a * s.lam) yo ∧
    approx_condition_B (𝒮 p).T s j (s.scaled_lambda a * s.lam) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) yo ∧
    dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (yo (mv_polynomial_var_image (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) l))) ≤ s.scaled_lambda a * s.lam
def _root_.bounded_height_framework.valuation_basis_data.eventually_rat_approximation_pow4 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.valuation_basis_data.good_filter, ∀ 𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ almost_every_def (s.scaled_lambda a) fun p => ∃ yh, approx_condition_D (𝒮 p).T j (s.scaled_lambda a * s.lam) yh ∧
    ∀ E, zmod_equidistribution_main s E (zmod_to_int_lift (mv_polynomial_var_image (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (yh E)) ≤ s.scaled_lambda a * s.lam
def _root_.bounded_height_framework.valuation_basis_data.four_distinct_indices (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.valuation_basis_data.good_filter, ∀ 𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    good_element_condition_growth_sequence_moments 𝒮 (s.scaled_lambda a) (s.scaled_lambda a * s.lam) y (fun p => (𝒮 p).T.q j) (zmod_to_int_lift (mv_polynomial_var_image (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.bounded_height_framework.valuation_basis_data.eventually_approx_in_range (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.valuation_basis_data.good_filter, ∀ (𝒮 : good_tuple_structure_truncated_gauge_approximation A n C₀ s) (z : ℝ), 10 * s.restricted_involution_structure n C₀ ≤ z →
  z ≤ C₁ * s.J → rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G j) z (s.scaled_lambda a) (s.ratio_mod_p * j * z + s.lam ^ c)
end entropy_decomposition_determinant.probabilistic_independence_bounds
