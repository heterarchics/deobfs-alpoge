module

public import Proofs.grid_weighted_sums
public import Proofs.siegel_lemma_conditions
public import Proofs.large_sieve_condition
public import Proofs.group_indexed_integral_sum
public import Proofs.sieve_density_frobenius

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def ceil_beta_over_eta (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉

def bounded_frequency_condition_spectral_character_approximation (β₀ η : ℝ) (n : ℕ) (f : ℤ → ℕ) : Prop :=
  (∀ k, f k ≤ n) ∧ ∀ k, f k ≠ 0 → 0 ≤ k ∧ (k + 1) * η ≤ β₀

def weighted_sum_over_range {N : ℕ} (β₀ η : ℝ) (f : Fin N → ℤ → ℕ) : ℝ :=
  η * ∑ k ∈ Finset.Ico 0 (ceil_beta_over_eta β₀ η), (∑ t, (f t k : ℝ)) / N

def main_sieve_bound_statement : Prop :=
  ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N ∧ 1 ≤ M ∧ ((N * n * M : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) ∧ c₁ * n ≤ weighted_sum_over_range β₀ η f ∧
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
      ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h : ℝ), mirror_pair_structure c B x sc h →
      ∀ J : ∀ α : Fin N × Fin n × Fin M,
          w.field_sieve_data sc ((fun _ => q) α) (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) h η),
        w.multi_sieve_quality J (x ^ a')
          (h * (∑ α : Fin N × Fin n × Fin M,
              grid_function_type.wt (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) η n 0 (ceil_beta_over_eta β₀ η)) * Real.log q +
            (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def galois_indexed_function {K B : ℕ} (g : Fin K → ℤ → ℕ) (g' : Fin B → Bool → ℤ → ℕ) (τ : L ≃ₐ[ℚ] L) :
    Fin K ⊕ Fin B → (L ≃ₐ[ℚ] L) → ℤ → ℕ
  | .inl t, τ' => if τ' = τ then g t else fun _ => 0
  | .inr t, τ' => g' t (decide (τ' = τ))

def galois_sieve_bound_statement : Prop :=
  ∀ w₀ : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∃ (K closed_ball_in_X : ℕ) (g : Fin K → ℤ → ℕ) (g' : Fin closed_ball_in_X → Bool → ℤ → ℕ), 1 ≤ K ∧ (closed_ball_in_X : ℝ) ≤ C * K ∧
      ((K + closed_ball_in_X : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (g t)) ∧ (∀ t b, bounded_frequency_condition_spectral_character_approximation β₀ η n (g' t b)) ∧
      c₁ * n ≤ weighted_sum_over_range β₀ η g ∧
      ∀ (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L), w.tomasking_structure = w₀.tomasking_structure →
      ∀ (sc : sieve_parameter_context) (h : ℝ), galois_siegel_lemma_conditions w c B x sc h → ∀ τ : L ≃ₐ[ℚ] L,
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
      ∀ J : ∀ ν : Fin K ⊕ Fin closed_ball_in_X,
          w.valuation_lifting sc ((fun _ => q) ν) fun τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (galois_indexed_function L g g' τ ν τ')) h η,
        large_sieve_condition w J (x ^ a')
          (h * (∑ ν : Fin K ⊕ Fin closed_ball_in_X, ∑ τ' : L ≃ₐ[ℚ] L,
              grid_function_type.wt (grid_function_type.exists_J_prime_halved (galois_indexed_function L g g' τ ν τ')) η n 0 (ceil_beta_over_eta β₀ η)) * Real.log q +
            K * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

end Field

section term_nunejx

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

def shifted_reversed_index (K s : ℕ) (ψ : ℕ → ℕ) : ℤ → ℕ := fun i =>
  if 0 ≤ i ∧ i + s + 1 ≤ K then ψ ((K : ℤ) - 1 - s - i).toNat else 0

open Classical in
def fiber_sum_of_weighted_function {N I : ℕ} (η : ℝ) (block_diagonal_matrix_house_bound_infrastructure : Fin N → Fin I) (start : Fin N → ℕ)
    (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : Fin I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ ν ∈ Finset.univ.filter (fun ν => block_diagonal_matrix_house_bound_infrastructure ν = b), stepped_function_value η (fun j => (ψ ν τ j : ℝ)) (start ν) u

open Classical in
def fiber_decomposition_bound_statement : Prop :=
  ∀ w₀ : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 10 →
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L), w.tomasking_structure = w₀.tomasking_structure → ∀ (sc : sieve_parameter_context) (h : ℝ), galois_siegel_lemma_conditions w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (N I : ℕ) (block_diagonal_matrix_house_bound_infrastructure : Fin N → Fin I), (N : ℝ) ≤ x ^ a → (I : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun ν => block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℝ) ≤ x) →
    ∀ (start num : Fin N → ℕ) (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ ν τ j, ψ ν τ j ≤ num ν) → (∀ ν, (num ν : ℝ) ≤ x) →
      (∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0) →
      (∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ ν ν', ν ≠ ν' → block_diagonal_matrix_house_bound_infrastructure ν = block_diagonal_matrix_house_bound_infrastructure ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
        (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η) →
    ∀ D : ℝ, ∀ J : ∀ ν : Fin N, w.valuation_lifting sc ((fun _ => q) ν) fun τ' =>
        grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index K (start ν) (ψ ν τ'))) h η,
      large_sieve_condition w J (x ^ a) D (x ^ (-A)) →
      ∑ b, prime_expansion_integral (arith_frob_density L) K₀ (Real.log x) (fiber_sum_of_weighted_function L η block_diagonal_matrix_house_bound_infrastructure start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_of_weighted_function L η block_diagonal_matrix_house_bound_infrastructure start ψ b) +
          ∑ b, (weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_of_weighted_function L η block_diagonal_matrix_house_bound_infrastructure start ψ b) *
              top_val (Real.log x) (fiber_sum_of_weighted_function L η block_diagonal_matrix_house_bound_infrastructure start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_of_weighted_function L η block_diagonal_matrix_house_bound_infrastructure start ψ b)) +
          C * ∑ ν, (num ν : ℝ) ^ 2 * Real.exp (-((start ν : ℝ) * η)) + I / Real.sqrt x

end term_nunejx

end spectral_character_approximation
