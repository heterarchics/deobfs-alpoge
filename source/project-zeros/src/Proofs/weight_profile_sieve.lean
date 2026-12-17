module

public import Proofs.zeta_approximation_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

open Classical

def linear_decay_profile (r i : ℕ) : grid_function_type := fun j _ => Real.toNNReal (1 - ((i : ℝ) + j) / r)

def op_a (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : grid_function_type := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then linear_decay_profile r i j k
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

def exp_approximation_condition (η β : ℝ) (k : ℤ) : Prop :=
  7 / 5 * (1 - β) < Real.exp ((k + 1) * η) ∧ Real.exp (k * η) < 7 / 5 * (1 + β)

def exp_in_range_condition (η : ℝ) (k : ℤ) : Prop :=
  6 / 5 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 8 / 5

abbrev constrained_pair_type (n r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (n + 1) // n ≤ (α.2 : ℕ) + r}

def shifted_function_by_pair {n r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) (α : constrained_pair_type n r Λ) : ℤ → ℕ :=
  fun k => f α.1.1 k + α.1.2 - n

def capped_linear_profile (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : grid_function_type := fun j k =>
  if j < g k then
    Real.toNNReal (((r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r)
  else 0

abbrev extended_index_type_sieve_construction_estimates (m r : ℕ) (Λ : Type) (N₁ : ℕ) : Type := (constrained_pair_type m r Λ × Fin N₁) × Fin (r + 1)

def composed_weight_profile {m r : ℕ} {Λ : Type} {N₁ : ℕ} (f : Λ → ℤ → ℕ) (α : extended_index_type_sieve_construction_estimates m r Λ N₁) : grid_function_type :=
  capped_linear_profile r (shifted_function_by_pair f α.1.1) α.2

def total_weight_sum (η : ℝ) (m r : ℕ) {Λ : Type} [Fintype Λ] (N₁ : ℕ) (f : Λ → ℤ → ℕ) : ℝ :=
  ∑ α : extended_index_type_sieve_construction_estimates m r Λ N₁, grid_function_type.wt (composed_weight_profile f α) η r 0 ⌈Real.log 1.9 / η⌉

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

structure weight_structure_sieve_construction_estimates (sc : sieve_parameter_context) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (q q₁ : ℕ) [NeZero q] [NeZero q₁] (local_embedding : Φ × Fin (r + 1) → grid_function_type) (k₀ : ℤ)
    (D R o ν lo U δ δ₁ S Λ e : ℝ) where
  h_weight_ineq : ∀ α j k, (local_embedding α j k : ℝ) ≤ r * ((local_embedding α j k : ℝ) - local_embedding α (j + 1) k)
  weight_bound : ∀ α j k, local_embedding α j k ≤ op_a r η k₀ α.2 j k
  support_outside_range : ∀ α j k, ¬ exp_in_range_condition η k → local_embedding α j k = 0
  weight_eq_log_growth : ∀ α j k, exp_approximation_condition η β k → local_embedding α j k = linear_decay_profile r α.2 j k
  y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)
  rat : shift_invariance_bounds y R D o
  ball_bounds : y_common_value y ≤ ν
  abv : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (local_embedding α).iterative_join h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α : Φ × Fin (r + 1), structure_with_cell_distance_bound w sc q₁ ((op_a r η k₀ α.2).iterative_join h η),
    (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ α)) →
      Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))
  mod : valuation_ordering_property y S Λ e
  q1_t_pow_le_q : (q₁ : ℝ) * sc.T ^ 10 ≤ q

end spectral_character_approximation.sieve_construction_estimates
