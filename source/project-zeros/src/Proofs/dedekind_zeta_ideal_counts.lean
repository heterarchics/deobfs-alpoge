import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.height_one_spectrum_norm

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace spectrum_fiber_properties

variable {K : Type*} [Field K] [NumberField K]

private lemma support_subset_finite_set_dedekind_zeta_ideal_counts {M : Type*} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M)
    (n : ℕ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) ⊆
      ((finite_height_one_spectrum_bounded_norm (K := K) n).toFinset : Set (HeightOneSpectrum (𝓞 K))) := by
  intro v boolean_component_weight
  rw [Function.mem_support] at boolean_component_weight
  obtain ⟨k, hk, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · simp [h] at kernel_nonzero_2

private lemma height_one_norm_bound (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hN⟩ := abs_norm_is_prime_power v
  rw [hN]
  calc 2 ≤ p := hp.two_le
    _ ≤ p ^ f := Nat.le_self_pow (by omega) _

private lemma log_abs_norm_nonneg_dedekind_zeta_ideal_counts (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
  Real.log_nonneg (by exact_mod_cast (by have := height_one_norm_bound v; omega :
    1 ≤ Ideal.absNorm v.asIdeal))

private lemma log_sum_over_n_pow_t_bound (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      Real.log (Ideal.absNorm v.asIdeal) := by
  have h2 := height_one_norm_bound v
  have nonvanishing_log_representation := log_abs_norm_nonneg_dedekind_zeta_ideal_counts v
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Nat.pow_right_injective h2 (ha.2.trans hb.2.symm)
  calc ((Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ 1 * Real.log (Ideal.absNorm v.asIdeal) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) nonvanishing_log_representation
    _ = _ := one_mul _

theorem nonneg_dedekind_zeta_ideal_counts (n : ℕ) : 0 ≤ ideal_power_sum_real K n := by
  unfold ideal_power_sum_real
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact log_abs_norm_nonneg_dedekind_zeta_ideal_counts v
  · exact le_rfl

theorem le_finrank_vonMangoldt (n : ℕ) :
    ideal_power_sum_real K n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  unfold ideal_power_sum_real
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (support_subset_finite_set_dedekind_zeta_ideal_counts (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ v ∈ (finite_height_one_spectrum_bounded_norm (K := K) n).toFinset,
      v ∉ (finite_height_one_spectrum_bounded_norm (K := K) n).toFinset.filter
        (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k)) →
      (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    intro v boolean_component_weight h_mem_set_3
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ite_eq_right_iff]
    intro h
    exfalso
    apply h_mem_set_3
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨boolean_component_weight, k, hk, h⟩
  rw [← Finset.sum_subset (Finset.filter_subset _ _) house_zero_eq_zero_house_function_and_theta_polynomials]
  rcases ((finite_height_one_spectrum_bounded_norm (K := K) n).toFinset.filter
      (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k))).eq_empty_or_nonempty
    with hS | ⟨v0, cons_le_sum_pairs⟩
  · rw [hS, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨drop_first_var_aeval, transition_matrix_existence, h_mem_image_2⟩ := Finset.mem_image.mp (Finset.mem_filter.mp cons_le_sum_pairs).2
  rw [Finset.mem_Icc] at transition_matrix_existence
  obtain ⟨p, f, hp, hf, hN⟩ := abs_norm_is_prime_power v0
  have hn : n = p ^ (f * drop_first_var_aeval) := by rw [← h_mem_image_2, hN, pow_mul]
  have hΛ : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hn, ArithmeticFunction.vonMangoldt_apply_pow (Nat.mul_ne_zero (by omega) (by omega)),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [hΛ]
  refine (Finset.sum_le_sum fun v _ => log_sum_over_n_pow_t_bound v n).trans (log_norm_sum_bound_dedekind_zeta_ideal_counts p hp _ ?_)
  intro v boolean_component_weight
  obtain ⟨k, hk, h_val_lt_one_4⟩ := Finset.mem_image.mp (Finset.mem_filter.mp boolean_component_weight).2
  rw [Finset.mem_Icc] at hk
  have hd : Ideal.absNorm v.asIdeal ∣ n := by
    rw [← h_val_lt_one_4]; exact dvd_pow_self _ (by omega)
  rw [hn] at hd
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h2 := height_one_norm_bound v
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := by
    rintro rfl
    rw [hi, pow_zero] at h2
    omega
  rw [hi]
  exact dvd_pow_self p kernel_preservation_bounded_height_polynomials_and_eigenform_exi

end spectrum_fiber_properties

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

theorem coeff_norm_le_hecke_character_lseries (c : HeckeCharacter K) (n : ℕ) :
    ‖c.ideal_power_sum_complex n‖ ≤ spectrum_fiber_properties.ideal_power_sum_real K n := by
  classical
  unfold ideal_power_sum_complex spectrum_fiber_properties.ideal_power_sum_real
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (spectrum_fiber_properties.support_subset_finite_set_dedekind_zeta_ideal_counts
      (fun v k => c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (spectrum_fiber_properties.support_subset_finite_set_dedekind_zeta_ideal_counts (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  have nonvanishing_log_representation := spectrum_fiber_properties.log_abs_norm_nonneg_dedekind_zeta_ideal_counts v
  split_ifs
  · rw [norm_mul, norm_pow, Complex.norm_of_nonneg nonvanishing_log_representation]
    exact mul_le_of_le_one_left nonvanishing_log_representation (pow_le_one₀ (norm_nonneg _) (c.norm_le_one _))
  · simp

theorem coeff_equals (n : ℕ) : (stab_one K).ideal_power_sum_complex n = spectrum_fiber_properties.ideal_power_sum_real K n := by
  classical
  unfold ideal_power_sum_complex spectrum_fiber_properties.ideal_power_sum_real
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (stab_one K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (spectrum_fiber_properties.support_subset_finite_set_dedekind_zeta_ideal_counts
      (fun v k => (stab_one K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (spectrum_fiber_properties.support_subset_finite_set_dedekind_zeta_ideal_counts (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · show (1 : ℂ) ^ k * _ = _
    rw [one_pow, one_mul]
  · simp

end HeckeCharacter

end invariant_function_structure
