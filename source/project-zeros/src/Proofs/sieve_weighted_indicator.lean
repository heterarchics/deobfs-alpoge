module
public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.probabilistic_independence_bounds_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def approximation_condition_sieve_approximation (sc : sieve_parameter_context) (τ' : ℝ) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F) (e : ℝ) : Prop :=
  ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → sc.ω.weight_exception_sum_bound e fun P =>
    ∀ E : product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      (∀ α, probability_x (fun o => E o α ≠ slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ') →
      dist (w.A.field_map P (y.Y X)) ((w.core P).core_morphism_map (yp P E)) ≤ e

def weighted_indicator_sum_sieve_approximation_2 (g : Parameters) (f : ℕ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then (g.pairing_map i).indicator 1 μ else 0

def scaled_weighted_indicator_sum (g : Parameters) (f : ℕ → ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.range g.K, if j < f i then
    (((5 * r + (r - (l + j)) - (l + j + 1 - f i) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0)) • (g.pairing_map i).indicator 1 μ
    else 0

def weighted_indicator_sum_sieve_approximation_3 (g : Parameters) (U : Finset ℕ) (r : ℕ) (l : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ U.filter (· < g.K), ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) • (g.pairing_map i).indicator 1 μ

end spectral_character_approximation.normalization_structure
