module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.stepped_function_inequalities

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

theorem nonneg_D_when_N_zero (hN : tendsto_to_zero_transverse_tendsto.N = 0) : 0 ≤ tendsto_to_zero_transverse_tendsto.D := by
  haveI : IsEmpty (Fin tendsto_to_zero_transverse_tendsto.N) := by rw [hN]; infer_instance
  obtain ⟨y, hy, -⟩ := tendsto_to_zero_transverse_tendsto.large_sieve_cond (fun ν => isEmptyElim ν) (by
    refine ⟨⟨∅, ?_⟩, fun c => ?_⟩
    · intro x x' _
      exact Subsingleton.elim _ _
    · simp only [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one, div_one]
      have hc : ∀ ω : product_finite_type, (fun ν : Fin tendsto_to_zero_transverse_tendsto.N => (isEmptyElim ν : product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) ω) = c :=
        fun ω => Subsingleton.elim _ _
      simp only [hc, eq_self_iff_true, probability_x, Set.setOf_true]
      simp)
  exact (Ext.functional_nonneg _ hy.fin).trans hy.ht

end spectral_character_approximation.stepped_function_inequalities
