module

public import Proofs.sieve_weight_construction
public import Proofs.binomial_cone_transform
public import Proofs.galois_sieve_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def construct_modular_element (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  w.omega_is_good.cone_module_from_family P n (fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => A ν.1.1 ν.1.2)
    fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) o => cone_evaluation_bounds.binomial_power_matrix (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2

open Classical in
def corner_distance_structure (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (S : ℝ) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ} (q : ℕ) [NeZero q]
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : ∀ P : Nat.Primes, (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (R B e δ : ℝ) : Prop :=
  ∀ Z : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D q, uniform_random_variable (fun o (ν : κ × Fin (r + 1)) => Z ν o) →
    ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.evasion_condition_field_sieve_construction_2 P n (delta_i S) (E P) fun ν => w.twisted_module_map 1 (Z ν)) →
          approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y (fun P => construct_modular_element w P n A (s P) (E P)) e δ

def valuation_and_integral_element_tools (ω : prime_weight_structure) (S : ℝ) (n q : ℕ) : Prop := ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q

def parameter_conditions (ω : prime_weight_structure) (n k : ℕ) {N : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ) : Prop :=
  0 < h ∧ 0 < η ∧ 1 ≤ n ∧ k ≤ n ∧ (∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) ∧ β₀ ≤ 1 / 100 ∧ 1 ≤ h ∧
    ∀ P ∈ ω.S, 2 * h ≤ ((P : ℕ) : ℝ)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
