module
public import Proofs.extended_variable_vector

@[expose] public section

namespace bounded_height_framework.V.homogeneous_aeval_and_localization

open NumberField IsDedekindDomain MvPolynomial diophantine_approximation_height_bounds

noncomputable def ring_of_integers_equiv_homogeneous_aeval_and_localization : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem mem_iff_mapped_mem (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    ring_of_integers_equiv_homogeneous_aeval_and_localization x ∈ I.map ring_of_integers_equiv_homogeneous_aeval_and_localization ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective ring_of_integers_equiv_homogeneous_aeval_and_localization ring_of_integers_equiv_homogeneous_aeval_and_localization.surjective).1 h
    exact ring_of_integers_equiv_homogeneous_aeval_and_localization.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem ring_of_integers_equiv_homogeneous_aeval_and_localization

theorem abs_norm_preserved (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map ring_of_integers_equiv_homogeneous_aeval_and_localization) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map ring_of_integers_equiv_homogeneous_aeval_and_localization) ring_of_integers_equiv_homogeneous_aeval_and_localization rfl).toEquiv

theorem mapped_ideal_is_principal (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map ring_of_integers_equiv_homogeneous_aeval_and_localization := by
  rw [abs_norm_preserved]
  exact Int.ideal_span_absNorm_eq_self _

theorem int_mem_ideal_iff_dvd (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, mapped_ideal_is_principal, ← mem_iff_mapped_mem, map_intCast, Int.cast_id]

theorem height_one_abs_norm_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have left_kernel_of_one_minus_eps : (v.asIdeal.map ring_of_integers_equiv_homogeneous_aeval_and_localization).IsPrime := Ideal.map_isPrime_of_equiv ring_of_integers_equiv_homogeneous_aeval_and_localization
  rw [← mapped_ideal_is_principal] at left_kernel_of_one_minus_eps
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 left_kernel_of_one_minus_eps)

theorem valuation_ne_one_iff_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n := by
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← int_mem_ideal_iff_dvd, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem abs_norm_injective_on_spectrum : Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map ring_of_integers_equiv_homogeneous_aeval_and_localization = w.asIdeal.map ring_of_integers_equiv_homogeneous_aeval_and_localization := by
    rw [← mapped_ideal_is_principal, ← mapped_ideal_is_principal, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← mem_iff_mapped_mem, h', mem_iff_mapped_mem]

variable {k : ℕ}

theorem abs_norm_in_prime_factors_homogeneous_aeval_and_localization (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ))
    (frame_derivative_formula : ∀ j : Fin 1, ∃ b : Fin (k + 2), v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (prod_variables_mv_poly k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)) :
    Ideal.absNorm v.asIdeal ∈ (∏ j, a j).natAbs.primeFactors := by
  have H_product_rule : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hdvd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ ∏ j, a j := by
    by_contra hnd
    have house_one_le_one_house_function_and_theta_polynomials : ∀ i, v.valuation ℚ (a i : ℚ) = 1 := by
      intro i
      by_contra hi
      exact hnd (((valuation_ne_one_iff_dvd v (a i)).1 hi).trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
    obtain ⟨b, hb⟩ := frame_derivative_formula 0
    simp only [prod_variables_mv_poly, map_prod, aeval_X, map_div₀, house_one_le_one_house_function_and_theta_polynomials, div_one, Finset.prod_const_one, one_pow] at hb
    exact lt_irrefl _ hb
  rw [Nat.mem_primeFactors]
  exact ⟨height_one_abs_norm_prime v, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 H_product_rule⟩

theorem log_bound_for_nonzero_integer_tuples (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) :
    (pair_construction_homogeneous_aeval_and_localization k).height_from_valuations (F := ℚ) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) ≤
      Real.log (radical_diophantine_approximation_height_bounds (∏ j, a j).natAbs) := by
  unfold Pair.height_from_valuations
  rw [Module.finrank_self, Nat.cast_one, div_one]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ∀ j : Fin 1, ∃ b : Fin (k + 2),
    v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (prod_variables_mv_poly k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)} with hS
  change ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S ⊆
      (((∏ j, a j).natAbs.primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, frame_derivative_formula, rfl⟩
    exact abs_norm_in_prime_factors_homogeneous_aeval_and_localization a ha v frame_derivative_formula
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    abs_norm_injective_on_spectrum.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (radical_diophantine_approximation_height_bounds (∏ j, a j).natAbs : ℝ) := by
        rw [radical_diophantine_approximation_height_bounds, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end bounded_height_framework.V.homogeneous_aeval_and_localization
