module

public import Proofs.grid_weighted_sums
public import Proofs.large_sieve_condition
public import Proofs.field_sieve_approximation_5
public import Proofs.shifted_pair_sum
public import Proofs.three_point_counting_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section main_construction_data_additive_combinatorics_sieve

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L)

def scaled_pair_of_spectral_projections {σ : Type} {q : σ → ℕ} (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) :
    σ × (L ≃ₐ[ℚ] L) → product_finite_type → 𝓞 L :=
  fun i o => i.2 • w.twisted_module_map 1 (X i.1) o

open Classical in
def uniform_distribution_property (ω : prime_weight_structure) (S : ℝ) (n : ℕ) {σ : Type} [Fintype σ]
    (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : ∀ α, product_finite_type → vec_mod_q w.D (q α), uniform_random_variable (fun o α => X α o) → w.approximation_with_fixed_radius ω S n a (scaled_pair_of_spectral_projections w X) B e

def approximation_bound_exists_sieve_cone_convolution_main_constructions (ω : prime_weight_structure) (y : w.W.M.F) (x : ∀ P : Nat.Primes, (w.A.res P).M.F) (e δ : ℝ) : Prop :=
  ∃ g : Nat.Primes → ℝ, (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e ∧
    ω.weight_exception_sum_bound δ fun P => dist (w.residual_map P y) (x P) ≤ g P + δ

end main_construction_data_additive_combinatorics_sieve

section Data

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

def weight_function_for_triple (β : Fin N × Fin n × Fin M) : ℕ → ℝ → ℝ≥0 :=
  grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f β.1 k - β.2.1) h η

def weight_function_sum_over_finite (t : Fin N) : ℕ → ℝ → ℝ≥0 :=
  ∑ k' : Fin n, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f t k - k') h η

def quaternion_lie_algebra_lift (r : ℕ) (β : Fin N × Fin n × Fin M) : cone_evaluation_bounds.mono_data r :=
  weight_function_linear r (weight_function_for_triple f h η β) (weight_function_sum_over_finite (n := n) f h η β.1)

def combined_weight_element_with_hbar (r : ℕ) (ℏ : ℝ) (β : Fin N × Fin n × Fin M) : cone_evaluation_bounds.mono_data r :=
  weight_function_adjusted r ℏ (weight_function_for_triple f h η β) (weight_function_sum_over_finite (n := n) f h η β.1)

end Data

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
