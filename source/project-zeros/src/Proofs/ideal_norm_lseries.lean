import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.hecke_lseries_bounds
import Proofs.height_one_spectrum_norm

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex IsDedekindDomain

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private def log_coefficient_from_ideal_powers (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) / (Real.log n : ℂ)

private theorem height_one_norm_bound (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hpf⟩ := spectrum_fiber_properties.abs_norm_is_prime_power v
  rw [hpf]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private theorem norm_less_than_one_for_positive_re (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : ‖c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hq := height_one_norm_bound v
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))
      (by linarith)
  calc _ ≤ 1 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (c.norm_le_one _) (by positivity)
    _ < 1 := by rw [one_mul]; exact h1

private theorem one_minus_term_nonzero (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : 1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := norm_less_than_one_for_positive_re c v s hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

private theorem ls_term_formula (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) (k : ℕ) :
    LSeries.term (log_coefficient_from_ideal_powers c v) s (Ideal.absNorm v.asIdeal ^ k) =
      (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k := by
  have hq := height_one_norm_bound v
  rw [LSeries.term_def₀ (by simp [log_coefficient_from_ideal_powers])]
  rcases k with _ | m
  · simp [log_coefficient_from_ideal_powers]
  · have hsum : (∑ j ∈ Finset.Icc 1 (Ideal.absNorm v.asIdeal ^ (m + 1)),
        if Ideal.absNorm v.asIdeal ^ j = Ideal.absNorm v.asIdeal ^ (m + 1) then
          c.toFun v.asIdeal ^ j * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        c.toFun v.asIdeal ^ (m + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Finset.sum_eq_single (m + 1)]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Nat.pow_right_injective hq h) hb
      · intro h
        exfalso
        apply h
        rw [Finset.mem_Icc]
        exact ⟨by omega, (Nat.lt_pow_self (by omega)).le⟩
    have nonvanishing_log_representation : (Real.log ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℝ) : ℂ) =
        ((m : ℂ) + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hlq : (Real.log (Ideal.absNorm v.asIdeal) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    have hcp : ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    rw [log_coefficient_from_ideal_powers, hsum, nonvanishing_log_representation, hcp, mul_pow, Nat.cast_succ]
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

private theorem ls_summable_and_log_identity (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : LSeriesSummable (log_coefficient_from_ideal_powers c v) s ∧
      LSeries (log_coefficient_from_ideal_powers c v) s =
        -Complex.log (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have hq := height_one_norm_bound v
  have hinj : Function.Injective (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) :=
    Nat.pow_right_injective hq
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k),
      LSeries.term (log_coefficient_from_ideal_powers c v) s n = 0 := by
    intro n hn
    rw [LSeries.term_def₀ (by simp [log_coefficient_from_ideal_powers]), log_coefficient_from_ideal_powers, Finset.sum_eq_zero, zero_div, zero_mul]
    intro j _
    rw [ite_eq_right_iff]
    intro h
    exact absurd ⟨j, h⟩ hn
  have hcomp : (LSeries.term (log_coefficient_from_ideal_powers c v) s) ∘ (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) =
      fun k : ℕ ↦ (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k :=
    funext (ls_term_formula c v s)
  have hz := Complex.hasSum_taylorSeries_neg_log (norm_less_than_one_for_positive_re c v s hs)
  rw [← hcomp] at hz
  refine ⟨(hinj.summable_iff hsupp).mp hz.summable, ?_⟩
  rw [LSeries, ← hinj.tsum_eq (fun n hn ↦ ?_)]
  · exact hz.tsum_eq
  · by_contra h
    exact hn (hsupp n h)

private theorem coefficient_sum_over_primes (c : HeckeCharacter K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal) (n : ℕ) :
    (if ∀ ℓ ∈ T, ¬ ℓ ∣ n then 0 else c.ideal_power_sum_complex n / (Real.log n : ℂ)) =
      ∑ v ∈ P, log_coefficient_from_ideal_powers c v n := by
  split_ifs with H
  · symm
    refine Finset.sum_eq_zero fun v boolean_component_weight ↦ ?_
    obtain ⟨ℓ, ell_witness, h_split_eval_ne_zero⟩ := (hP v).1 boolean_component_weight
    rw [log_coefficient_from_ideal_powers, Finset.sum_eq_zero, zero_div]
    intro k hk
    rw [ite_eq_right_iff]
    intro hk'
    have from_membership := (Finset.mem_Icc.1 hk).1
    exact absurd (hk' ▸ dvd_pow h_split_eval_ne_zero (by omega)) (H ℓ ell_witness)
  · push Not at H
    obtain ⟨ℓ, ell_witness, h_exists_bound⟩ := H
    rw [HeckeCharacter.ideal_power_sum_complex, finsum_eq_sum_of_support_subset _ (s := P) ?_, Finset.sum_div]
    · rfl
    intro v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    obtain ⟨k, hk, transition_matrix_existence⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
    have main_result_q_submodule_and_formal_series : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact transition_matrix_existence (by simp [h])
    rw [Finset.mem_coe, hP]
    obtain ⟨p, f, hp, hf, hpf⟩ := spectrum_fiber_properties.abs_norm_is_prime_power v
    have h1 : ℓ ∣ (p ^ f) ^ k := by rw [← hpf, main_result_q_submodule_and_formal_series]; exact h_exists_bound
    have ring_equiv_mul_div_identity : ℓ = p :=
      (Nat.prime_dvd_prime_iff_eq (hT ℓ ell_witness) hp).1
        ((hT ℓ ell_witness).dvd_of_dvd_pow ((hT ℓ ell_witness).dvd_of_dvd_pow h1))
    refine ⟨ℓ, ell_witness, ?_⟩
    rw [hpf, ring_equiv_mul_div_identity]
    exact dvd_pow_self p hf.ne'

private theorem ls_summable_for_re_gt_one (c : HeckeCharacter K) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.ideal_power_sum_complex n / (Real.log n : ℂ)) s := by
  have hΛ : Summable fun n ↦ ‖LSeries.term c.ideal_power_sum_complex s n‖ :=
    summable_norm_iff.mpr (c.lservice_summable_for_coeff hs)
  show Summable (LSeries.term _ s)
  refine Summable.of_norm_bounded (hΛ.div_const (Real.log 2)) fun n ↦ ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [LSeries.term]
    all_goals positivity
  · have quadratic_form_real_part_nonnegativity : n ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero quadratic_form_real_part_nonnegativity, LSeries.term_of_ne_zero quadratic_form_real_part_nonnegativity]
    have h_log_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have linear_le_tower : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show c.ideal_power_sum_complex n        / (Real.log n : ℂ) / (n : ℂ) ^ s =
      (c.ideal_power_sum_complex n / (n         : ℂ) ^ s) * ((Real.log n : ℝ) : ℂ)⁻¹ by ring]
    rw [norm_mul, norm_inv,     Complex.norm_real, Real.norm_of_nonneg h_log_pos.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.log_pos (by norm_num)) linear_le_tower) (norm_nonneg _)

theorem existence_nonvanishing_analytic_factor (c : HeckeCharacter K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ (∀ s : ℂ, 0 < s.re → A s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → A s * c.LSeries_2 s =
        exp (LSeries (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_power_sum_complex n / (Real.log n : ℂ) else 0)
          s) := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 K) | ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal}.Finite := by
    refine Set.Finite.subset (T.finite_toSet.biUnion
      (t := fun ℓ ↦ {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}})
      fun ℓ hℓ ↦ Ideal.finite_factors (by simp [(hT ℓ hℓ).ne_zero])) ?_
    rintro v ⟨ℓ, ell_witness, h_split_eval_ne_zero⟩
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, ell_witness, ?_⟩
    show v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨p, f, hp, hf, hpf⟩ := spectrum_fiber_properties.abs_norm_is_prime_power v
    have ring_equiv_mul_div_identity : ℓ = p := (Nat.prime_dvd_prime_iff_eq (hT ℓ ell_witness) hp).1
      ((hT ℓ ell_witness).dvd_of_dvd_pow (hpf ▸ h_split_eval_ne_zero))
    have hmem := Ideal.absNorm_mem v.asIdeal
    rw [hpf, Nat.cast_pow] at hmem
    rw [ring_equiv_mul_div_identity]
    exact v.isPrime.mem_of_pow_mem f hmem
  set P := hfin.toFinset with h_p_def_3
  have hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal := fun v ↦ by
    rw [h_p_def_3, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun s ↦ ∏ v ∈ P, (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)),
    ?_, ?_, ?_⟩
  · refine Differentiable.fun_finsetProd fun v _ ↦ ?_
    have zero_character_bounded_denominator : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      have := height_one_norm_bound v
      exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
    exact (differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl zero_character_bounded_denominator)))
  · intro s hs
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ one_minus_term_nonzero c v s hs
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [c.log_derivative_Lseries_identity hs]
    have bilinear_form_action_on_f_i := ls_summable_for_re_gt_one c s hs
    have h_lseries_summable : ∀ v ∈ P, LSeriesSummable (log_coefficient_from_ideal_powers c v) s :=
      fun v _ ↦ (ls_summable_and_log_identity c v s hs0).1
    have hrS : LSeriesSummable (∑ v ∈ P, log_coefficient_from_ideal_powers c v) s := LSeriesSummable.sum h_lseries_summable
    have hfg : (fun n ↦ c.ideal_power_sum_complex n / (Real.log n : ℂ)) =
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_power_sum_complex n / (Real.log n : ℂ) else 0) +
          ∑ v ∈ P, log_coefficient_from_ideal_powers c v := by
      funext n
      rw [Pi.add_apply, Finset.sum_apply, ← coefficient_sum_over_primes c T hT P hP n]
      split_ifs <;> simp
    have h_bound_instance : LSeriesSummable
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_power_sum_complex n / (Real.log n : ℂ) else 0) s := by
      have := bilinear_form_action_on_f_i.sub hrS
      rw [hfg, add_sub_cancel_right] at this
      exact this
    rw [hfg, LSeries_add h_bound_instance hrS, LSeries_sum h_lseries_summable, Complex.exp_add, Complex.exp_sum]
    have hloc : ∀ v ∈ P, exp (LSeries (log_coefficient_from_ideal_powers c v) s) =
        (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
      intro v _
      rw [(ls_summable_and_log_identity c v s hs0).2, Complex.exp_neg, Complex.exp_log
        (one_minus_term_nonzero c v s hs0)]
    rw [Finset.prod_congr rfl hloc, mul_left_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (one_minus_term_nonzero c v s hs0), mul_one]

end

end invariant_function_structure.hecke_characters_and_lseries
