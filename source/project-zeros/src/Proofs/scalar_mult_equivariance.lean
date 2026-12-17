module
public import Proofs.sieve_equidistribution_bound
public import Proofs.cone_family_admissibility
public import Proofs.sum_map_equivariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.scalar_mult_equiv_constructions

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.sieve_equidistribution Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem scalar_mult_preserves_condition_scalar_mult_equiv_constructions {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem equiv_scaled_construction_instance (P : Nat.Primes) (n : ℕ) (a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, decreasing_truncated_sequence_prop n (a' α))
    (c : ℝ≥0) (v : option_int_type) :
    Eqv fun E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => c • conditional_main_term (w := w) P n (fun φ l => a' (φ, l)) E v := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ c]
  congr 1
  by_cases h7 : 7 ≤ (P : ℕ)
  · exact admissible_system_maps.group_action_commutes_with_aggregate P n h7 (fun φ l => a' (φ, l)) (fun φ i => ha (φ, i)) v hE γ
  · unfold conditional_main_term
    simp only [h7, ↓reduceDIte]
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.smul_zero_eq_zero_indexed_family_kernel_3 γ

theorem equiv_image_product_bound_instance (P : Nat.Primes) (n : ℕ) {k : ℕ} (ν : Fin k → ℤ) (nd : Fin k → option_int_type) (t : ℝ≥0)
    (c ρ₀ : Fin k → ℝ≥0) (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hst : ∀ i α, decreasing_truncated_sequence_prop n (g i α))
    (C : ℝ≥0) (pt : ℤ × ℤ) :
    Eqv fun E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) =>
      C • fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some (ν i))) (one_point_weighted_sum_sieve_equidistribution (w := w) P n ν nd t c ρ₀ g E)
        (projective_point_mod_p_sieve_equidistribution (P : ℕ) pt) := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ C, sum_map_equivariance]
  congr 2
  funext u
  unfold one_point_weighted_sum_sieve_equidistribution
  split_ifs with h
  · exact equiv_scaled_construction_instance P n (fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ h.choose) • g h.choose α)
      (fun α => scalar_mult_preserves_condition_scalar_mult_equiv_constructions (hst _ α) _) (t * c h.choose) (nd h.choose) γ E hE
  · exact entropy_decomposition_determinant.probabilistic_independence_bounds.smul_zero_eq_zero_indexed_family_kernel_3 γ

end spectral_character_approximation.main_sieve_estimate.scalar_mult_equiv_constructions
