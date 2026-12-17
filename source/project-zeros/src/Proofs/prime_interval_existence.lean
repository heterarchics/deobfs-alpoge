module

public import Proofs.arith_frob_density_one
public import Proofs.prime_power_sum_formula
public import Proofs.frobenius_density_bound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.independent_set_frobenius_density

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_in_interval_existence (hC : smooth_sum_bound_property (arith_frob_density L)) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ q₀ : ℕ, q₀.Prime ∧ arith_frob_density L 1 q₀ = 1 ∧ X ≤ q₀ ∧ (q₀ : ℝ) ≤ 2 * X := by
  obtain ⟨C, hC'⟩ := hC 0
  obtain ⟨X₀, h_x_nonneg⟩ := asymptotic_growth_bound (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) C
    (by exact_mod_cast Fintype.card_pos)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hlt⟩ := h_x_nonneg X hX
  by_contra kernel_nonzero_2
  push_neg at kernel_nonzero_2
  have H : ∀ p : ℕ, p.Prime → X ≤ p → (p : ℝ) ≤ 2 * X → arith_frob_density L 1 p = 0 := by
    intro p hp h_pow_bound_42 hp2
    by_contra h0
    have hpos : 0 < arith_frob_density L 1 p := lt_of_le_of_ne (frobenius_density_nonneg 1 p) (Ne.symm h0)
    have h1 := arith_frob_density_one_when_positive hpos
    have h2 := kernel_nonzero_2 p hp h1 h_pow_bound_42
    linarith
  have bound_monotone_exponent := dyadic_increment_bound (arith_frob_density L) (fun c p => frobenius_density_nonneg c p)
    (fun c p => frobenius_density_le_one c p) hX1 H
  have h2 := hC' 1 (2 * X) (by linarith)
  have h1 := hC' 1 X hX1
  rw [abs_le] at h2 h1
  have e : 2 * X / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = 2 * (X / Fintype.card (L ≃ₐ[ℚ] L)) := by ring
  linarith [h2.1, h1.2]

end spectral_character_approximation.independent_set_frobenius_density
