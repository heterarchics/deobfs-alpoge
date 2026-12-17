module

public import Proofs.zmod_lift_equidistribution
public import Proofs.sieve_weighted_indicator

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.weighted_module_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

def scaled_weighted_family (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : mono_data r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def weighted_smul_module_construction {sc : sieve_parameter_context} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (g α)) :
    approximation_data_field_sieve_construction w (∀ α, ZMod (Q α)) :=
  approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction

def conditional_system_evaluation (P : Nat.Primes) (n : ℕ) (a : Φ → mono_data r) (E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : option_int_type) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then span_of_finset_pairwise Finset.univ fun φ => cone_family_by_option_int (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

def weighted_sum_module_element (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : product_finite_type → ∀ α : Φ × Fin (r + 1), ZMod (Q α)) :
    (w.core P).W'.M.F :=
  span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction (w.core P).W' fun o => restrict_zmod_family i (A o)) ⊞₂
    ρ₀ • kernel_quotient_path_construction (w.core P).W' A

end spectral_character_approximation.sieve_equidistribution.weighted_module_construction
