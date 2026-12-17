module
public import Proofs.crt_triple_reconstruction
public import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation.entropy_via_factorization

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

theorem entropy_bound_via_prime_factorization {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) (ch : Finset σ) (q ceiling_of_N : σ → ℕ)
    [∀ α, NeZero (q α)] [∀ α, NeZero (ceiling_of_N α)] {z : ℝ} (hz : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (h_n_inl : ∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α)
    (hL : ∑ j, Real.log (Q j) ≤ 2 * z) (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N) (hC : uniform_random_variable C) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
  have log_height_bound : ∀ k : {k : σ × Fin N // k.1 ∈ ch},
      Real.log (((q k.1.1 : ℕ) : ℝ) * ((ceiling_of_N k.1.1 : ℕ) : ℝ)) ≤ 3 * z := by
    intro k
    have zero_character_bounded_denominator : ((q k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    have valuation_bound_submodule_2 : ((ceiling_of_N k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    rw [Real.log_mul zero_character_bounded_denominator valuation_bound_submodule_2]
    have log_bound_26 : Real.log ((ceiling_of_N k.1.1 : ℕ) : ℝ) ≤ 2 * z := by
      rw [h_n_inl _ k.2, product_primes_containing, Nat.cast_prod, Real.log_prod]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hL
        intro j _ _
        exact Real.log_nonneg (by exact_mod_cast (Q j).2.one_lt.le)
      · intro j _
        exact_mod_cast (Q j).2.ne_zero
    linarith [hq k.1.1]
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.H hC, Fintype.card_pi]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_prod, Nat.cast_mul]
  rw [Real.log_prod (fun k _ => mul_ne_zero (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _))]
  have hcard : (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) ≤ (Fintype.card σ : ℝ) * N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
  calc ∑ k : {k : σ × Fin N // k.1 ∈ ch}, Real.log (((q k.1.1 : ℕ) : ℝ) * ((ceiling_of_N k.1.1 : ℕ) : ℝ))
        ≤ ∑ _k : {k : σ × Fin N // k.1 ∈ ch}, 3 * z := Finset.sum_le_sum fun k _ => log_height_bound k
    _ = (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) * (3 * z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ : ℝ) * N * (3 * z) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 3 * z * ((Fintype.card σ : ℝ) * N) := by ring

end spectral_character_approximation.crt_frame_approximation.entropy_via_factorization
