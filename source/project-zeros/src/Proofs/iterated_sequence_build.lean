module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_triple_sum
public import Proofs.partial_sum_weighted_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : main_structure_spectral_character_approximation L)

def step_count (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ := V.2 / E.m₁ + 1

def iterate_pair (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : (L ≃ₐ[ℚ] L) × ℕ := (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * V.1, V.2 - k * E.m₁)

def eval_iterated (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ :=
  if k < E.step_count V then f (E.iterate_pair V k).1 (E.iterate_pair V k).2 else 0

open Classical in
def normalized_iterated_value (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℝ :=
  if ∀ k' < k, E.eval_iterated f V k' = 0 then E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2 / E.P else E.exponential_threshold_diophantine_approximation_main_10 (E.iterate_pair V k).2

def build_sequence_diophantine_approximation_main_10 (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ → ℝ :=
  modular_action_structure.support_function_variation.sigma_family (E.step_count V) (E.eval_iterated f V) (E.normalized_iterated_value f V)

def build_scaled_sequence (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ → ℝ :=
  modular_action_structure.support_function_variation.adjusted_partial_sum (E.step_count V) (E.eval_iterated f V) (E.normalized_iterated_value f V) (E.g.β / E.sc.T) k

def sum_family {ι : Type} [Fintype ι] (f : ι → quotient_valid_sections L) : quotient_valid_sections L := fun τ j => ∑ a, f a τ j

structure good_family_conditions_diophantine_approximation_main_10 {ι : Type} [Fintype ι] (f : ι → quotient_valid_sections L) (n m F : ℕ) (Λ : ℝ) : Prop where
  n_at_least_one : 1 ≤ n
  n_le_m : n ≤ m
  h_f_le_m : F ≤ m
  m_le_z : (m : ℝ) ≤ E.Z
  m_leq_D_n : m ≤ E.sc.n
  depth_le : ∀ a τ j, f a τ j ≤ n
  alg_closure_degree_bound : ∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup
  disjoint : ∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0
  galois_action_inj : ∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.galois_action_shift x = E.galois_action_shift y → x = y
  flat_sum_bounded_by_M : ∀ V, E.fiber_sum (sum_family f) V ≤ F
  poly_sqrt_over_sqrt_le_power : ∀ a τ j, f a τ j ≠ 0 → E.exponential_threshold_diophantine_approximation_main_10 (j + 1) ≤ Λ
  h_field_bound_2 : (F : ℝ) * Λ / E.P ≤ E.A
  lam_nonneg : 0 ≤ Λ

def reverse_step_index (i : ℕ) : ℕ := (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - i) / E.m₁

end spectral_character_approximation.main_structure_spectral_character_approximation

end
