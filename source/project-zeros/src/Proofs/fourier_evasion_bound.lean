module
public import Proofs.galois_field_measurable_bound
public import Proofs.uniform_extension_bounds
public import Proofs.bounded_sieve_integrability
public import Proofs.cone_shift_subtraction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem implies_unit {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : product_finite_type → ZMod ((P : ℕ) ^ n)} {V : product_finite_type → 𝓞 L} (h : w.good_reduction_condition_field_sieve_construction P n τ E V) :
    w.valid_modular_assignment P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨additive_combinatorics_sieve.property_preserved_under_unit_reindexing h.1, fun _ => h.2⟩

theorem implies_sum {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E E' : product_finite_type → ZMod ((P : ℕ) ^ n)} {V V' : product_finite_type → 𝓞 L} (h : w.good_reduction_condition_field_sieve_construction P n τ E V) (h' : w.good_reduction_condition_field_sieve_construction P n τ E' V')
    (hp : uniform_random_variable (shifted_pair E E')) :
    w.valid_modular_assignment P n τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨additive_combinatorics_sieve.sum_extension_preserves_property hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem main_construction_data_additive_combinatorics_sieve.fourier_coefficient_sqrt_log_bound (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (h_card_sum_2 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : product_finite_type → ZMod (P : ℕ)} (he : uniform_random_variable e) :
    norm_from_origin (w.omega_is_good.filter_set_def P γ e) ≤ Real.sqrt (Real.log P) :=
  additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.fourier_coefficient_sqrt_log_bound w.omega_is_good P h_card_sum_2 hγ he

end additive_combinatorics_sieve.Field.field_galois_approximation
