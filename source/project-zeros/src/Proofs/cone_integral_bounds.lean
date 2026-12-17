module
public import Proofs.cone_pairwise_bounds
public import Proofs.gaussian_factor_summation
public import Proofs.limiting_density_stabilization
public import Proofs.admissible_valuation_limit

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime]

def cone_element_from_finset {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : linear_recurrence_and_polynomial_bounds p M :=
  complex_place_gaussian_factor p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)

def cone_defect_term (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

def cone_scaled_sum (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * limiting_density N fun v => d v m μ / μ.toNNReal

def cone_upper_bound (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + cone_defect_term N (a - c) m μ) / 2

def cone_lower_bound_cone_evaluation_decomposition_2 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - cone_defect_term N (a - c) m μ) / 2

def cone_integral_difference (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in open_interval_one_to_p p, ((cone_scaled_sum N (a - c) m μ : ℝ) ^ 2 - (cone_defect_term N (a - c) m μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p

def cone_split_complement (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then combined_subspace U else if i = m then (1 - ε) • combined_subspace U else 0

def cone_split_remainder (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then combined_subspace U else if i = m then ε • combined_subspace U else 0

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

def cone_normalized_average (S : zeta_measure_structure D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : product_finite_type → ZMod (p ^ n)) : linear_recurrence_and_polynomial_bounds p W.M :=
  (N.card : ℝ≥0)⁻¹ • cone_element_from_finset N fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (combined_subspace U)) (truncate_at_j m (combined_subspace U)) E₁ E₂ v

end additive_combinatorics_sieve.Cone
