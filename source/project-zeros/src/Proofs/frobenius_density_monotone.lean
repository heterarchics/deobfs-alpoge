module

public import Proofs.parameter_construction_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.independent_set_frobenius_density

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monotone_upper_independent_set_frobenius_density {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {c₁ c c' : ℕ} (h : galois_sieve_existence_property L w c₁ c) (hc : c ≤ c') :
    galois_sieve_existence_property L w c₁ c' := by
  intro β sc g hW a q zero_character_bounded_denominator hst hon imaginary_part_inequality hq h_q_exists_3
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have w_continuous_on : w.scaled_approximation_condition_field_sieve_construction c sc g sc.T := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w hW hT hc
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.1.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hS : sc.ω.S.Nonempty := by
    by_contra kernel_nonzero_2
    rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero_2
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [kernel_nonzero_2, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hS
  have hY : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans (sc.scaled_component_has P hP).2
  have hq' : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t hc) (pow_nonneg hY _)) hq
  obtain ⟨J⟩ := h β sc g w_continuous_on a q hst hon imaginary_part_inequality hq' h_q_exists_3
  have h_continuous_3 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hc
  refine ⟨⟨J.Y, J.eqv, J.apply_satisfies, J.fix, fun X hX => ?_, J.names⟩⟩
  obtain ⟨y, hy, hd⟩ := J.approx X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono h_continuous_3,
    hy.ht.trans (mul_le_mul_of_nonneg_left h_continuous_3 (by linarith))⟩, hd⟩

end spectral_character_approximation.independent_set_frobenius_density
