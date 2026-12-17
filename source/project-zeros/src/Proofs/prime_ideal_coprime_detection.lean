import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.artin_l_function_characters
import Proofs.dedekind_zeta_functional_eq
import Proofs.dedekind_zeta_coefficients
import Proofs.hecke_lseries_bounds
import Proofs.hecke_frobenius_ideals
import Proofs.ramification_ideal_bounds
import Proofs.hecke_gamma_factor_differentiability
import Proofs.ideal_norm_lseries
import Proofs.hecke_character_norm_decomp

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex Filter Topology

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

private theorem prime_ideal_contains_prime_factor {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) :
    ∀ a : ℕ, a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P := by
  refine Nat.recOnMul (motive := fun a => a ≠ 0 → (a : S) ∈ P → ∃ ℓ ∈ a.primeFactors, (ℓ : S) ∈ P)
    ?_ ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro _ h
    rw [Nat.cast_one] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  · intro p hp _ h
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩, h⟩
  · intro a b ha hb hab h
    rw [Nat.cast_mul] at h
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have corollary_Q : b ≠ 0 := right_ne_zero_of_mul hab
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨ℓ, hℓ, h_obtain_third⟩ := ha ha0 h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_right a b) hab hℓ, h_obtain_third⟩
    · obtain ⟨ℓ, hℓ, h_obtain_third⟩ := hb corollary_Q h
      exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_left b a) hab hℓ, h_obtain_third⟩

private theorem prime_elem_divides {S : Type} [CommRing S] (P : Ideal S) (hP : P.IsPrime) (ℓ a : ℕ)
    (hℓ : ℓ.Prime) (h_obtain_third : (ℓ : S) ∈ P) (h_in_annihilator : (a : S) ∈ P) : ℓ ∣ a := by
  by_contra h
  have hc : IsCoprime (ℓ : ℤ) (a : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hℓ.coprime_iff_not_dvd).mpr h)
  obtain ⟨u, v, huv⟩ := hc.map (Int.castRingHom S)
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left _ h_obtain_third) (P.mul_mem_left _ h_in_annihilator)

private theorem finite_prime_set_coprime_modulus {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [IsGalois K K'] (c' : HeckeCharacter K') :
    ∃ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → artin_l_frobenius.has_ramification_above K K' p → ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K'),
        (∀ ℓ ∈ T, ¬ ℓ ∣ Ideal.absNorm v.asIdeal) → IsCoprime v.asIdeal c'.modulus) := by
  obtain ⟨R, hR⟩ := artin_l_frobenius.congruence_subgroups_units.ramified_primes_finset (K := K) (M := K')
  have r_nonneg : ∀ p ∈ R, Ideal.absNorm p ≠ 0 := fun p hp => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm0 : Ideal.absNorm c'.modulus ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact c'.modulus_ne_bot
  have valuation_bound_submodule_2 : Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p ≠ 0 :=
    mul_ne_zero hm0 (Finset.prod_ne_zero_iff.mpr r_nonneg)
  refine ⟨(Ideal.absNorm c'.modulus * ∏ p ∈ R, Ideal.absNorm p).primeFactors,
    fun ℓ hℓ => (Nat.mem_primeFactors.mp hℓ).1, ?_, ?_⟩
  · intro p hp h_diff_det_hyp
    have h_has_fderiv_3 : p ∈ R := (hR p).2 ⟨hp, h_diff_det_hyp⟩
    obtain ⟨ℓ, hℓ, mem_prime_factors⟩ :=
      prime_ideal_contains_prime_factor p hp.isPrime _ (r_nonneg p h_has_fderiv_3) (Ideal.absNorm_mem p)
    exact ⟨ℓ, Nat.primeFactors_mono (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h_has_fderiv_3) _) valuation_bound_submodule_2 hℓ,
      mem_prime_factors⟩
  · intro v boolean_component_weight
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra kernel_nonzero_2
    have hle : c'.modulus ≤ v.asIdeal :=
      calc c'.modulus ≤ v.asIdeal ⊔ c'.modulus := le_sup_right
        _ = v.asIdeal := (v.isMaximal.eq_of_le kernel_nonzero_2 le_sup_left).symm
    have cons_le_sum_pairs : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    obtain ⟨ℓ, hℓ, h_split_eval_ne_zero⟩ := prime_ideal_contains_prime_factor v.asIdeal v.isPrime _ cons_le_sum_pairs (Ideal.absNorm_mem _)
    have mem_prime_factors := Nat.mem_primeFactors.mp hℓ
    have hdvd : ℓ ∣ Ideal.absNorm c'.modulus :=
      prime_elem_divides v.asIdeal v.isPrime ℓ _ mem_prime_factors.1 h_split_eval_ne_zero (hle (Ideal.absNorm_mem _))
    exact boolean_component_weight ℓ (Nat.mem_primeFactors.mpr ⟨mem_prime_factors.1, dvd_mul_of_dvd_left hdvd _, valuation_bound_submodule_2⟩) mem_prime_factors.2.1

theorem exists_character_with_property_hecke_characters_and_lseries (hr : Artin_from_Hecke) (hhk : Hecke_functional_equation_and_growth)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → HeckeCharacter K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (smooth_sum_bound_property.choose_artin_l_function hr χ).toFun I)
    (hp : c'.is_trivial) :
    ∃ χ : Gal(K'/K) →* ℂˣ, (d χ).is_trivial := by
  classical
  by_contra kernel_nonzero_2
  push Not at kernel_nonzero_2
  obtain ⟨T, h_cd_positive, t_coprime, coprime_modulus⟩ := finite_prime_set_coprime_modulus (K := K) c'
  have hΛ : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) →
      (HeckeCharacter.stab_one K').ideal_power_sum_complex n = ∑ χ ∈ smooth_sum_bound_property.all_characters_finset K K', (d χ).ideal_power_sum_complex n := by
    intro n hn
    rw [← character_sum_decomposition hr hab c c' hc' d hd T t_coprime n hn]
    unfold HeckeCharacter.ideal_power_sum_complex
    refine finsum_congr fun v => Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h
    · have from_membership : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      have hcop : IsCoprime v.asIdeal c'.modulus :=
        coprime_modulus v fun ℓ hℓ h_forall_k_j => hn ℓ hℓ (by rw [← h]; exact dvd_pow h_forall_k_j from_membership)
      rw [hp v.asIdeal v.ne_bot hcop]
      rfl
    · rfl
  choose f hfd hfeq using fun χ : Gal(K'/K) →* ℂˣ => existence_differentiable_factorization hhk (d χ)
  choose A normalized_cross_term h_result_5 h_a_2 using fun χ : Gal(K'/K) →* ℂˣ => existence_nonvanishing_analytic_factor (d χ) T h_cd_positive
  obtain ⟨A1, nilpotency_transfer, h_bound_4, h_nonvanishing_7⟩ := existence_nonvanishing_analytic_factor (HeckeCharacter.stab_one K') T h_cd_positive
  have hsum : ∀ χ : Gal(K'/K) →* ℂˣ, ∀ s : ℂ, 1 < s.re → LSeriesSummable
      (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).ideal_power_sum_complex n / (Real.log n : ℂ) else 0) s := by
    intro χ s hs
    have hg : LSeriesSummable ((1 / (Real.log 2 : ℂ)) • (d χ).ideal_power_sum_complex) s :=
      (HeckeCharacter.lservice_summable_for_coeff (d χ) hs).smul _
    refine Summable.of_norm_bounded (Summable.norm hg) fun n => LSeries.norm_term_le s ?_
    have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rcases lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp <;> positivity
      · have nonvanishing_log_representation : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos linear_le_tower, abs_of_pos (linear_le_tower.trans_le nonvanishing_log_representation),
          one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) linear_le_tower nonvanishing_log_representation
    · rw [norm_zero]
      exact norm_nonneg _
  have fiber_product_construction : ∀ s : ℂ, 1 < s.re →
      A1 s * dedekindZeta K' s = ∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ s * f χ s := by
    intro s hs
    have h1 : ∀ χ : Gal(K'/K) →* ℂˣ, A χ s * f χ s = exp (LSeries
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then (d χ).ideal_power_sum_complex n / (Real.log n : ℂ) else 0) s) := by
      intro χ
      rw [hfeq χ s hs]
      simp only [kernel_nonzero_2 χ, ↓reduceIte, one_mul]
      exact h_a_2 χ s hs
    rw [Finset.prod_congr rfl fun χ _ => h1 χ, ← Complex.exp_sum,
      ← LSeries_sum fun χ _ => hsum χ s hs, ← HeckeCharacter.dirichlet_series_eq_dedekind_zeta (K := K') s, h_nonvanishing_7 s hs]
    congr 2
    funext n
    rw [Finset.sum_apply]
    split_ifs with h
    · rw [hΛ n h, Finset.sum_div]
    · simp
  have hres := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K'
  have a1_tendsto : Tendsto (fun x : ℝ => A1 x) (𝓝[>] 1) (𝓝 (A1 1)) := by
    have := (nilpotency_transfer.continuous.comp continuous_ofReal).tendsto 1
    exact this.mono_left nhdsWithin_le_nhds
  have hL := a1_tendsto.mul hres
  have hR : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ x * f χ x)
      (𝓝[>] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ x * f χ x) :=
      (continuous_ofReal.sub continuous_const).mul (continuous_finsetProd _ fun χ _ =>
        ((normalized_cross_term χ).continuous.comp continuous_ofReal).mul ((hfd χ).continuous.comp continuous_ofReal))
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have heq : (fun x : ℝ => A1 x * ((x - 1 : ℝ) * dedekindZeta K' x)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ => ((x : ℂ) - 1) * ∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ x * f χ x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← fiber_product_construction x (by simpa using hx)]
    push_cast
    ring
  have hlim := tendsto_nhds_unique_of_eventuallyEq (by simpa using hL) hR heq
  rcases mul_eq_zero.mp hlim with h | h
  · exact h_bound_4 _ (by simp) h
  · exact dedekindZeta_residue_ne_zero K' (by exact_mod_cast h)

end

end invariant_function_structure.hecke_characters_and_lseries
