module

public import Proofs.parameter_construction_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace independent_set_frobenius_density

theorem exists_power_interval_containing_q {Q : ℕ} (hQ : 2 ≤ Q) {u q : ℝ} (hu : 0 < u) (h_exists_u_2 : u ≤ q) :
    ∃ r : ℕ, (Q : ℝ) ^ r * u ≤ q ∧ q < (Q : ℝ) ^ (r + 1) * u := by
  classical
  have h_q_plus_one_bound : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hex : ∃ r : ℕ, q < (Q : ℝ) ^ r * u := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (q / u) h_q_plus_one_bound
    exact ⟨r, by rwa [div_lt_iff₀ hu] at hr⟩
  have hr₀ : q < (Q : ℝ) ^ Nat.find hex * u := Nat.find_spec hex
  have kernel_nonzero_2 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at hr₀
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero kernel_nonzero_2
  refine ⟨r, ?_, by rw [show r + 1 = Nat.find hex by omega]; exact hr₀⟩
  exact not_lt.mp (Nat.find_min hex (show r < Nat.find hex by omega))

theorem sum_bound_by_log_times_length {h : masking_structure L} {c : ext_group_action_structure h.toExt} (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) {M ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hP : ∀ p ∈ s, ((p.1.P : ℕ) : ℝ) ≤ M) (hlen : ∀ p ∈ s, (S p).len ≤ ℓ) :
    average_gap S s ≤ s.card * (Real.log M * ℓ) := by
  unfold average_gap
  calc ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * (S p).len ≤ ∑ _p ∈ s, Real.log M * ℓ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.pos
        have h_last_bound_3 : 0 ≤ Real.log ((p.1.P : ℕ) : ℝ) := Real.log_natCast_nonneg _
        have hw0 : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p := div_nonneg h_last_bound_3 (Nat.cast_nonneg _)
        have hw : h.normalized_log_norm_field_ext_galois_submodule p ≤ Real.log M := by
          have w_bound_2 : Real.log ((p.1.P : ℕ) : ℝ) ≤ Real.log M := Real.log_le_log hP0 (hP p hp)
          refine le_trans ?_ w_bound_2
          unfold Ext.normalized_log_norm_field_ext_galois_submodule
          rcases Nat.eq_zero_or_pos (Fintype.card h.D) with h0 | h0
          · rw [h0, Nat.cast_zero, div_zero]; exact h_last_bound_3
          · exact div_le_self h_last_bound_3 (by exact_mod_cast h0)
        calc h.normalized_log_norm_field_ext_galois_submodule p * (S p).len ≤ h.normalized_log_norm_field_ext_galois_submodule p * ℓ := mul_le_mul_of_nonneg_left (hlen p hp) hw0
          _ ≤ Real.log M * ℓ := mul_le_mul_of_nonneg_right hw hℓ
    _ = s.card * (Real.log M * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem exists_large_prime_not_dividing_discriminant (L : Type) [Field L] [NumberField L] :
    ∃ Q : ℕ, Q.Prime ∧ 5 ≤ Q ∧ ¬ (Q : ℤ) ∣ NumberField.discr L := by
  obtain ⟨Q, hQ, hQp⟩ := Nat.exists_infinite_primes (5 + (NumberField.discr L).natAbs)
  refine ⟨Q, hQp, by omega, fun hd => ?_⟩
  have h0 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
  have h1 : Q ∣ (NumberField.discr L).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa using this
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
  omega

end independent_set_frobenius_density

end spectral_character_approximation
