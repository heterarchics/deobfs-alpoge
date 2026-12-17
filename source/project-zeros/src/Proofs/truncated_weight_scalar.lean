module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.convex_sum_pairing_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.truncation_and_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem truncated_weight_scalar_product (E : main_structure_spectral_character_approximation L) {r q : ℕ} (hr : 1 ≤ r) (t : ℝ) (X : product_finite_type → vec_mod_q E.w.D q) :
    E.weighted_sum_motive (fun j => if j < r then max t 0 else 0) r X = t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  have h0 : ∀ i ∈ Finset.range (k + 1), i ≠ k →
      ((fun j : ℕ => if j < k + 1 then max t 0 else 0) i -
          (fun j : ℕ => if j < k + 1 then max t 0 else 0) (i + 1)).toNNReal •
        kernel_quotient_path_construction E.w.W (E.lift_to_power (i + 1) X) = 0 := by
    intro i hi hik
    have h1 : i < k + 1 := Finset.mem_range.1 hi
    have h2 : i + 1 < k + 1 := by omega
    simp only [if_pos h1, if_pos h2, sub_self, Real.toNNReal_zero]
    exact normed_smul_metric_space.zero_smul' _
  unfold spectral_character_approximation.main_structure_spectral_character_approximation.weighted_sum_motive
  rw [additive_combinatorics_sieve.sum_single_nonzero _ _ hk h0]
  simp only [if_pos (Nat.lt_succ_self k), if_neg (lt_irrefl (k + 1)), sub_zero]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal', Real.coe_toNNReal', max_eq_left (le_max_right t 0)]

end spectral_character_approximation.main_structure_spectral_character_approximation.truncation_and_approximation_bounds

end

