module

public import Proofs.sieve_weighted_bounds
public import Proofs.frobenius_twist_primes

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.prime_weight_entropy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weight_formula_log_norm (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) :
    w.normalized_log_norm_field_ext_galois_submodule p = Real.log ((p.1.P : ℕ) : ℝ) / Module.finrank ℚ L := by
  simp only [Ext.normalized_log_norm_field_ext_galois_submodule]
  rw [← Module.finrank_eq_card_basis w.b]

theorem h_nonneg_sieve_error_offset_bounds (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) : 0 ≤ w.normalized_log_norm_field_ext_galois_submodule p := by
  rw [weight_formula_log_norm]
  exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem harmonic_sum_bound_log (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ)) ≤ 1 + Real.log M := by
  calc ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ))
      = (harmonic M : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

theorem weighted_prime_sum_bound_prime_weight_entropy_bounds (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (M : ℕ) (s : Finset (place_type_measure_minkowski_constructions L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) ≤ M) :
    ∑ p ∈ s, w.normalized_log_norm_field_ext_galois_submodule p / ((p.1.P : ℕ) : ℝ) ≤ Real.log M * (1 + Real.log M) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ P : Nat.Primes, P ∈ S ↔ (P : ℕ) ≤ M :=
    ⟨(Finset.range (M + 1)).preimage (fun P : Nat.Primes => (P : ℕ))
      (fun a _ b _ hab => Subtype.ext hab), fun _ =>
      (Finset.mem_preimage.trans Finset.mem_range).trans Nat.lt_succ_iff⟩
  let e : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), fun a b hab => Subtype.ext hab⟩
  have hsub : s ⊆ additive_combinatorics_sieve.Field.field_galois_approximation.primes_in_set_finset (L := L) S :=
    fun p hp => (additive_combinatorics_sieve.Field.field_galois_approximation.mem_primes_in_set_finset_iff S p).2 ((hS _).2 (hs p hp))
  have h := additive_combinatorics_sieve.Field.field_galois_approximation.sum_log_primes_splitting (L := L) S (fun P => 1 / ((P : ℕ) : ℝ))
  have h_log_nonneg_16 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc ∑ p ∈ s, w.normalized_log_norm_field_ext_galois_submodule p / ((p.1.P : ℕ) : ℝ)
      ≤ ∑ p ∈ additive_combinatorics_sieve.Field.field_galois_approximation.primes_in_set_finset (L := L) S,
          w.normalized_log_norm_field_ext_galois_submodule p / ((p.1.P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg (h_nonneg_sieve_error_offset_bounds w p) (Nat.cast_nonneg _))
    _ = ∑ P ∈ S.filter (fun P => good_function_structure_probabilistic_independence_bounds L P),
          Real.log ((P : ℕ) : ℝ) * (1 / ((P : ℕ) : ℝ)) := by
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [weight_formula_log_norm]
        ring
    _ ≤ ∑ P ∈ S, Real.log M * (1 / ((P : ℕ) : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
          (Finset.sum_le_sum fun P hP => ?_)
        · intro P _ _
          exact mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
        · have eq_inv_right : (P : ℕ) ≤ M := (hS P).1 hP
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast P.2.pos) (by exact_mod_cast eq_inv_right)) (by positivity)
    _ = Real.log M * ∑ n ∈ S.map e, (1 / (n : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_map]
        rfl
    _ ≤ Real.log M * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => by positivity)).trans (harmonic_sum_bound_log M)) h_log_nonneg_16
        intro n hn
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hn
        exact Finset.mem_range.2 (Nat.lt_succ_of_le ((hS P).1 hP))

theorem equal_norm_prime_weight_sum_bound (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (Q : ℕ) (s : Finset (place_type_measure_minkowski_constructions L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) = Q) : ∑ p ∈ s, w.normalized_log_norm_field_ext_galois_submodule p ≤ Real.log Q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using Real.log_natCast_nonneg Q
  · have hsub : s ⊆ additive_combinatorics_sieve.Field.field_galois_approximation.primes_in_set_finset (L := L) {p₀.1.P} := fun p hp => by
      rw [additive_combinatorics_sieve.Field.field_galois_approximation.mem_primes_in_set_finset_iff, Finset.mem_singleton]
      exact Subtype.ext ((hs p hp).trans (hs p₀ hp₀).symm)
    have h := additive_combinatorics_sieve.Field.field_galois_approximation.sum_log_primes_splitting (L := L) {p₀.1.P} (fun _ => (1 : ℝ))
    calc ∑ p ∈ s, w.normalized_log_norm_field_ext_galois_submodule p
        ≤ ∑ p ∈ additive_combinatorics_sieve.Field.field_galois_approximation.primes_in_set_finset (L := L) {p₀.1.P}, w.normalized_log_norm_field_ext_galois_submodule p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => h_nonneg_sieve_error_offset_bounds w p)
      _ = ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes).filter (fun P => good_function_structure_probabilistic_independence_bounds L P),
            Real.log ((P : ℕ) : ℝ) * 1 := by
          rw [← h]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [weight_formula_log_norm, mul_one]
      _ ≤ ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes), Real.log ((P : ℕ) : ℝ) * 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun P _ _ => by rw [mul_one]; exact Real.log_natCast_nonneg _)
      _ = Real.log Q := by
          rw [Finset.sum_singleton, mul_one, hs p₀ hp₀]

end spectral_character_approximation.prime_weight_entropy_bounds

end
