module
public import Proofs.probabilistic_independence_map
public import Proofs.schanuel_constants_filter
public import Proofs.rational_approximation_shadowing

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.domination_data_structure.OpSubgroupStructure]
open normed_smul_metric_space
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (n C₀ : ℕ)
def _root_.bounded_height_framework.domination_data_structure.eventually_rational_approximation_probabilistic_independence_bounds (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (V : saturation_set → ℤ), parameter_size_constraints_complexity_degree_bounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (s.scaled_lambda a) (s.scaled_lambda a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.bounded_height_framework.domination_data_structure.paired_relation_structure (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ 𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ weight_exception_sum_bound (s.scaled_lambda a) fun p => ∃ yo, approx_condition_A (𝒮 p).T j (s.scaled_lambda a * s.lam) yo ∧
    equivariant_projection (𝒮 p).T s j (s.scaled_lambda a * s.lam) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) yo ∧
    dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)) l))) ≤ s.scaled_lambda a * s.lam
def _root_.bounded_height_framework.domination_data_structure.level_4_approximation_property (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ 𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ weight_exception_sum_bound (s.scaled_lambda a) fun p => ∃ yh, approx_condition_D (𝒮 p).T j (s.scaled_lambda a * s.lam) yh ∧
    ∀ E, zmod_equidistribution_main s E (inv_apply_2 (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yh E)) ≤ s.scaled_lambda a * s.lam
def _root_.bounded_height_framework.domination_data_structure.four_distinct_indices (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ 𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (s.scaled_lambda a) (s.scaled_lambda a * s.lam) y (fun p => (𝒮 p).T.q j) (inv_apply_2 (submodule_finite_support_basis (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.bounded_height_framework.domination_data_structure.bounded_rational_shadowing (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ (𝒮 : compatible_family_truncated_gauge_approximation A n C₀ s) (z : ℝ), 10 * s.sc_log_nat_ceil_bound n C₀ ≤ z →
  z ≤ C₁ * s.J → rational_shadowing_existence d 𝒮 (fun p => (𝒮 p).T.G j) z (s.scaled_lambda a) (s.sc_bound_coefficient * j * z + s.lam ^ c)
end entropy_decomposition_determinant.probabilistic_independence_bounds
