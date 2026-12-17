module

public import Proofs.shear_matrix_equidistribution
public import Proofs.binomial_cone_transform
import Proofs.distance_correction_invariance
import Proofs.kernel_equivariance_local
import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def filter_transform {m : ℕ} : option_int_type → (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ
  | none, Z => Z ∘ Fin.rev
  | some v, Z => binomial_power_matrix v Z

def filter_truncation {Φ : Type} {m : ℕ} (v : option_int_type) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) :
    Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => filter_transform v (fun l => x (p.1, l)) p.2

section linear_map_valuation_transfer

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def filter_family_construction (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) : w.A.M.F :=
  span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))

theorem filter_family_equivalence (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) : Eqv (filter_family_construction (w := w) v T) := by
  intro g X hX
  simp only [filter_family_construction]
  rw [smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun i _ => W_equivariance g (hX.1.comp fun x => filter_truncation v i (T x))

theorem filter_construction_mean_zero (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    (filter_family_construction (w := w) v T X).step_mean = 0 := by
  simp only [filter_family_construction]
  rw [additive_combinatorics_sieve.sum_zero_mean]
  exact Finset.sum_eq_zero fun i _ =>
    (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (hX.1.comp fun x => filter_truncation v i (T x)))).1

theorem filter_sum_preserves_property_sieve_constructions {Δ τ : Type} {Z : product_finite_type → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, stabilizer_of_coloring Z (u i)) : stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  intro g hg
  rw [smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun i hi => hu i hi g hg

theorem filter_construction_satisfies_property (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    stabilizer_of_coloring X (filter_family_construction (w := w) v T X) := by
  simp only [filter_family_construction]
  exact filter_sum_preserves_property_sieve_constructions _ fun i _ => (W_Z_satisfies_predicate (hX.1.comp fun x => filter_truncation v i (T x))).mono
    fun ω ω' h => congrArg (fun x => filter_truncation v i (T x)) h

def make_filter_object (m : ℕ) (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ) : approximation_data_field_sieve_construction w Γ where
  Y := filter_family_construction v T
  eqv := filter_family_equivalence v T
  mean := filter_construction_mean_zero v T
  fix := filter_construction_satisfies_property v T

end linear_map_valuation_transfer

section section_block_2

variable {Γ : Type} [Fintype Γ]

def example_values : Fin 3 → option_int_type := ![none, some (-2), some (-1)]

def mk_renaming_perm : option_int_type → ℝ≥0
  | none => 4
  | some _ => 3

theorem fin3_embedding_injective : Function.Injective (![0, 1, 2] : Fin 3 → ℤ) := by
  unfold Function.Injective
  decide

def scaled_combination_filter (ϖ : ℝ≥0) (R : ℕ) (z : option_int_type → approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ :=
  approximation_data_field_sieve_construction.smul 3 (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (z (example_values i)))

end section_block_2

end spectral_character_approximation.Filter
