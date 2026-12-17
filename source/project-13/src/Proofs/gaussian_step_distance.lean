import Proofs.log_weighted_prime_sums

section

open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.E.step_function_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice
open entropy_decomposition_determinant.measure_minkowski_constructions.mirror_pair_structure (support_function_set)

def gaussian_lipschitz_bound : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gaussian_tail_probability_entropy_decomposition_determinant d b - gaussian_tail_probability_entropy_decomposition_determinant d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def cross_sum_definition : Prop := ∀ (L : Type) [valued_complete_lattice L] (y : step_function_structure_entropy_decomposition_determinant L) (v : ℝ≥0), 0 < v →
  y.C_measure_equals = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = gaussian_tail_probability_entropy_decomposition_determinant (Real.sqrt v) c

def efficient_domain_existence : Prop := ∀ (L : Type) [valued_complete_lattice L] (x w : step_function_structure_entropy_decomposition_determinant L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.C_measure_equals = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  join_meet_val_diff (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def gaussian_dist_bound_prop : Prop := ∀ (A : adelic_structure) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.C_measure_equals = ProbabilityTheory.gaussianReal 0 v → dist (A.fiber_map_x P y) w ≤ e →
  join_meet_val_diff (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end bounded_height_framework.E.step_function_submodule_bounds

namespace bounded_height_framework.E.step_function_submodule_bounds

def decomposition_implies_sum_bounds : Prop := full_sum_bounds_and_degree_inequality → ideal_theory_coefficients
def full_chain_implication_rational_projection_lattice_bounds : Prop := integral_extension_automorphism → full_sum_bounds_and_degree_inequality → ideal_theory_coefficients → prime_exceptional_set_bound
def orthogonal_complement_implies_valuation_condition : Prop := reduction_lattice_bound → galois_root_adjoin
def quadratic_form_bound_implies_efficient_domain : Prop := gaussian_lipschitz_bound → cross_sum_definition → efficient_domain_existence
def gaussian_dist_bound_implication : Prop := efficient_domain_existence → gaussian_dist_bound_prop

end bounded_height_framework.E.step_function_submodule_bounds
