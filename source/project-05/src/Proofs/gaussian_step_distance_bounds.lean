module

public import Proofs.truncated_log_weighted_sum

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice
open entropy_decomposition_determinant.measure_minkowski_constructions.mirror_pair_structure (support_function_set)

def gaussian_lipschitz_bound : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gaussian_tail_probability_entropy_decomposition_determinant d b - gaussian_tail_probability_entropy_decomposition_determinant d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def cross_sum_definition : Prop := ∀ (L : Type) [valued_complete_lattice L] (y : step_function_structure_entropy_decomposition_determinant L) (v : ℝ≥0), 0 < v →
  y.C_measure_equals = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = gaussian_tail_probability_entropy_decomposition_determinant (Real.sqrt v) c

def efficient_domain_existence : Prop := ∀ (L : Type) [valued_complete_lattice L] (x w : step_function_structure_entropy_decomposition_determinant L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.C_measure_equals = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  join_meet_val_diff (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def reduction_step_distance_bound : Prop := ∀ (A : adelic_structure) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.C_measure_equals = ProbabilityTheory.gaussianReal 0 v → dist (A.res_functorial_map P y) w ≤ e →
  join_meet_val_diff (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ support_function_set m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ support_function_set m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)

def shifted_distance_log_sum_bound : Prop := ∀ (A : adelic_structure) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → truncated_log_weighted_sum A m φ (w.shift_by_neg_mean.step a) (w'.shift_by_neg_mean.step (a - φ)) ≤ ∑ ℓ ∈ support_function_set m, Real.log ℓ *
    dist ((A.pl ℓ).scale_selection ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).scale_selection ((m.factorization ℓ : ℝ≥0) • w'))

def shifted_distance_sqrt_bound : Prop := ∀ (A : adelic_structure) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → truncated_log_weighted_sum A m φ (w.shift_by_neg_mean.step a) (w'.shift_by_neg_mean.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ support_function_set m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).scale_selection ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).scale_selection ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)

def problem_valid : Prop := ∀ (A : adelic_structure) (y : A.M.F) (a : ℤ) (k : ℕ), A.finite_step_range_condition y →
  A.finite_step_range_condition (parameter_conditions.lower_component (a : ℝ) (k : ℝ≥0) y) ∧ A.finite_step_range_condition (parameter_conditions.upper_component (a : ℝ) (k : ℝ≥0) y)

def local_approximation_and_group_action : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ →
  d.D (parameter_conditions.upper_component (a : ℝ) (k : ℝ≥0) y) + d.D (parameter_conditions.lower_component (a : ℝ) (k : ℝ≥0) y) = d.D y

def shift_degree_step_bound : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (parameter_conditions.lower_component (a : ℝ) (k : ℝ≥0) y)

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle

def decomposition_implies_sum_bounds : Prop := full_sum_bounds_and_degree_inequality → tree_eval_degree_bound
def full_chain_implication_rational_projection_lattice_bounds : Prop := integral_extension_automorphism → full_sum_bounds_and_degree_inequality → tree_eval_degree_bound → small_exceptional_set_existence
def orthogonal_complement_implies_valuation_condition : Prop := local_term_lattice_bound → galois_root_adjoin
def quadratic_form_bound_implies_efficient_domain : Prop := gaussian_lipschitz_bound → cross_sum_definition → efficient_domain_existence
def efficient_domain_implies_no_valuation_minus_one : Prop := efficient_domain_existence → reduction_step_distance_bound
def triple_implication_to_complex : Prop := log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds → shifted_distance_log_sum_bound → shifted_distance_sqrt_bound

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle

