module

public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : main_structure_spectral_character_approximation L)

def weighted_sum_motive (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) : E.w.W.M.F :=
  span_of_finset_pairwise (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)

def size_condition_diophantine_approximation_main_10_3 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 ≤ q ∧ E.P ^ r * E.Υ ^ 4 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

open Classical in
def single_embedding_indicator (τ : L ≃ₐ[ℚ] L) (i f : ℕ) : quotient_valid_sections L := fun τ' j => if τ' = τ ∧ j = i then f else 0

open Classical in
def single_pair_truncation (σ : ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : weight_function_type L :=
  fun τ j k => if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0

open Classical in
def multi_pair_truncation (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) : weight_function_type L :=
  fun τ j k => if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0

end spectral_character_approximation.main_structure_spectral_character_approximation

end
