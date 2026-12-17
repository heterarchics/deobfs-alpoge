module

public import Proofs.sieve_weighted_bounds
public import Proofs.arithmetic_frobenius_automorphism

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.prime_sum_expansion {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B}
    {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ} (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (g : ℕ → (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * g (p.1.1.P : ℕ) (R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P * ∑ c, arith_frob_density L c P * g P c := by
  classical
  open spectral_character_approximation.frobenius_automorphism_2 in
  have hA : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * g (p.1.1.P : ℕ) (R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms =
      ∑ q ∈ R.supp with K₀ < (q.1.P : ℕ), tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule q * g (q.1.P : ℕ) (frobenius_automorphism q) := by
    rw [full_sieve_construction.min_as_double_indicator_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_attach R.supp (fun q => if K₀ < (q.1.P : ℕ) then
        tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule q * g (q.1.P : ℕ) (frobenius_automorphism q) else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [frobenius_uniqueness p.1 (R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms (R.L' p).frob]
    · rfl
  have hmaps : ∀ q ∈ R.supp.filter (fun q => K₀ < (q.1.P : ℕ)),
      (q.1.P : ℕ) ∈ (Finset.Iic (R.q₀ ^ 2)).filter (fun P => P.Prime ∧ K₀ < P) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases (R.mem_supp q).1 hq.1 with h | h
    · exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 h.2, q.1.P.2, hq.2⟩
    · exact absurd hq.2 (by rw [h]; exact not_lt.2 R.q_le_k0)
  rw [hA, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨h_subset_span, hPprime, hKP⟩ : P ≤ R.q₀ ^ 2 ∧ P.Prime ∧ K₀ < P := by
    rw [Finset.mem_filter, Finset.mem_Iic] at hP; exact ⟨hP.1, hP.2⟩
  have : Fact P.Prime := ⟨hPprime⟩
  have cone_satisfaction : ¬ (P : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    have kernel_nonzero_2 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (P : ℤ) ≤ |NumberField.discr L| :=
      Int.le_of_dvd (abs_pos.2 kernel_nonzero_2) ((dvd_abs _ _).2 hdvd)
    have h2 := R.log_discriminant_height_bound_reduction_valuation_roth
    omega
  have : Finite (𝓞 L →+* AlgebraicClosure (ZMod P)) := Nat.finite_of_card_ne_zero (by
    rw [card_all_embeddings_equals_degree (L := L) P cone_satisfaction]; exact Module.finrank_pos.ne')
  have : Fintype (𝓞 L →+* AlgebraicClosure (ZMod P)) := Fintype.ofFinite _
  have hB : ∑ q ∈ (R.supp.filter fun q => K₀ < (q.1.P : ℕ)) with (q.1.P : ℕ) = P,
      tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule q * g (q.1.P : ℕ) (frobenius_automorphism q) =
      ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P),
        Real.log P / Fintype.card tendsto_to_zero_transverse_tendsto.w.D * g P (arith_frob_at_prime cone_satisfaction ι) := by
    symm
    refine Finset.sum_bij (fun ι _ => (⟨⟨⟨P, hPprime⟩, ι⟩, cone_satisfaction⟩ : place_type_measure_minkowski_constructions L)) ?_ ?_ ?_ ?_
    · intro ι _
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inl ⟨hKP, h_subset_span⟩), hKP⟩, rfl⟩
    · intro a _ b _ h
      injection h with h1
      injection h1
    · intro q hq
      obtain ⟨⟨P', ι'⟩, hg'⟩ := q
      have hP' : P' = ⟨P, hPprime⟩ := Subtype.ext (Finset.mem_filter.1 hq).2
      subst hP'
      exact ⟨ι', Finset.mem_univ _, rfl⟩
    · intro ι _
      rfl
  rw [hB, ← Finset.mul_sum, sum_over_frobenius_conjugacy cone_satisfaction (g P), Module.finrank_eq_card_basis tendsto_to_zero_transverse_tendsto.w.b]
  have moller_character_formula : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≠ 0 := by
    have : 0 < Fintype.card tendsto_to_zero_transverse_tendsto.w.D := by
      rw [← Module.finrank_eq_card_basis tendsto_to_zero_transverse_tendsto.w.b]; exact Module.finrank_pos
    exact_mod_cast this.ne'
  field_simp

end spectral_character_approximation
