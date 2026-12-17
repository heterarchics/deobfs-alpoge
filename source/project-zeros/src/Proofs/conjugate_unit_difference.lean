module
public import Proofs.galois_data_reduction
public import Proofs.reduction_modulo_prime_power

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distinct_conjugates_unit_difference (ϖ : 𝓞 L) (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : main_construction_data_additive_combinatorics_sieve L, ∀ P : Nat.Primes, P ∈ w.multiplicative_submultiplicative → C ≤ ((P : ℕ) : ℝ) → ∀ n : ℕ,
      ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → IsUnit (w.sieve_map_definition P n (τ • ϖ) - w.sieve_map_definition P n (τ' • ϖ)) := by
  classical
  refine ⟨1 + ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ), ?_, ?_⟩
  · have h : 0 ≤ ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := by
      positivity
    linarith
  intro w P hP hC n τ τ' kernel_nonzero_2
  rw [← map_sub]
  set x : 𝓞 L := τ • ϖ - τ' • ϖ with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 (hconj τ τ' kernel_nonzero_2)
  have valuation_bound_submodule_2 : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  have h_small_valuation : ((Algebra.norm ℤ x).natAbs : ℝ) < ((P : ℕ) : ℝ) := by
    have opaque_X_property_from_group_data := Finset.single_le_sum (f := fun τ'' : L ≃ₐ[ℚ] L => ((Algebra.norm ℤ (τ • ϖ - τ'' • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ')
    have hout := Finset.single_le_sum
      (f := fun τ'' : L ≃ₐ[ℚ] L => ∑ sigma_var : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ'' • ϖ - sigma_var • ϖ)).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ τ)
    have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) ≤
        ∑ τ : L ≃ₐ[ℚ] L, ∑ τ' : L ≃ₐ[ℚ] L, ((Algebra.norm ℤ (τ • ϖ - τ' • ϖ)).natAbs : ℝ) := opaque_X_property_from_group_data.trans hout
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod ((P : ℕ) ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · by_contra norm_sq_eq_3
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hdvd := prime_norm_arithmetic_bounds.nonunit_divisible_by_prime P n _ norm_sq_eq_3
    have h1 : w.sieve_map_definition P 1 x = 0 := by
      rw [← w.reduction_compatible_with_projection hP hn x, ← ZMod.natCast_zmod_val (w.sieve_map_definition P n x), map_natCast]
      exact (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) _).2 (by rw [pow_one]; exact hdvd)
    have hd := w.P_divides_algebra_norm hP h1
    have hle : (P : ℕ) ≤ (Algebra.norm ℤ x).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 valuation_bound_submodule_2) (Int.natCast_dvd.1 hd)
    have hle' : ((P : ℕ) : ℝ) ≤ (Algebra.norm ℤ x).natAbs := by exact_mod_cast hle
    linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer
