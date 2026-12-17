import Mathlib
import Proofs.hecke_character_lseries
import Proofs.dedekind_zeta_convergence
import Proofs.prime_ideal_zeta_sum
import Proofs.prime_ideal_norm_bound
import Proofs.hecke_lseries_bounds
import Proofs.chebyshev_ideal_decomposition
import Proofs.dedekind_zeta_functional_eq
import Proofs.height_one_spectrum_norm
import Proofs.dedekind_zeta_ideal_counts

namespace invariant_function_structure

namespace artin_l_frobenius

namespace prime_ideal_zeta_sum

open NumberField NumberField.InfinitePlace Filter Topology

open IsDedekindDomain spectrum_fiber_properties

private noncomputable def higher_power_log_sum {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma higher_power_log_sum_nonneg {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ higher_power_log_sum n v := by
  unfold higher_power_log_sum
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma split_first_term_from_log_sum {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + higher_power_log_sum n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold higher_power_log_sum
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma zeta_sum_as_ideal_norm_log_sum {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    ideal_power_sum_real K n = ∑ v ∈ (finite_height_one_spectrum_bounded_norm (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold ideal_power_sum_real
  apply finsum_eq_sum_of_support_subset
  intro v boolean_component_weight
  rw [Function.mem_support] at boolean_component_weight
  obtain ⟨k, hk, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at kernel_nonzero_2 with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl kernel_nonzero_2

private lemma count_primes_with_given_norm {K : Type*} [Field K] [NumberField K] (n : ℕ) (B : ℕ)
    (hB : n ≤ B) :
    height_one_spectrum_count K n = (((finite_height_one_spectrum_bounded_norm (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold height_one_spectrum_count
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma zeta_sum_decomposition {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    ideal_power_sum_real K n = height_one_spectrum_count K n * Real.log n +
      ∑ v ∈ (finite_height_one_spectrum_bounded_norm (K := K) n).toFinset, higher_power_log_sum n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold ideal_power_sum_real higher_power_log_sum
    simp
  rw [zeta_sum_as_ideal_norm_log_sum, Finset.sum_congr rfl (fun v _ => split_first_term_from_log_sum n hn v),
    Finset.sum_add_distrib, count_primes_with_given_norm n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma main_term_lower_bound {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    height_one_spectrum_count K n * Real.log n ≤ ideal_power_sum_real K n := by
  rw [zeta_sum_decomposition n]
  have := Finset.sum_nonneg (fun v (_ : v ∈ (finite_height_one_spectrum_bounded_norm (K := K) n).toFinset) =>
    higher_power_log_sum_nonneg n v)
  linarith

theorem prime_ideal_zeta_sum_bound (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s ≤
        Real.log (dedekindZeta M s).re + C := by
  set C : ℝ := (({v : HeightOneSpectrum (𝓞 M) | Ideal.absNorm v.asIdeal = 1}.ncard : ℕ) : ℝ)
    with hC
  refine ⟨C, fun s hs => ?_⟩
  set D : ℝ := (Module.finrank ℚ M : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set b : ℕ → ℝ := fun n => ideal_power_sum_real M n / Real.log n / (n : ℝ) ^ s with hb
  have hE : LSeries (fun n ↦ (ideal_power_sum_real M n : ℂ) / (Real.log n : ℂ)) (s : ℂ) =
      ((∑' n, b n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [LSeries.term]
    split_ifs with h
    · simp [hb, h]
    · simp only [hb, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
        Complex.ofReal_natCast]
  have hz : dedekindZeta M s = ((Real.exp (∑' n, b n) : ℝ) : ℂ) := by
    rw [spectrum_fiber_properties.dedekind_zeta_log_formula (by simpa using hs), hE, Complex.ofReal_exp]
  rw [hz, Complex.ofReal_re, Real.log_exp]
  have corollary_Q : ∀ n, 0 ≤ b n := fun n =>
    div_nonneg (div_nonneg (nonneg_dedekind_zeta_ideal_counts n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le corollary_Q (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr hs).mul_left D)
    simp only [hb]
    rw [div_eq_mul_inv _ ((n : ℝ) ^ s)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h, div_zero]
      exact hD0
    · rw [div_le_iff₀ h]
      calc ideal_power_sum_real M n ≤ D * ArithmeticFunction.vonMangoldt n := le_finrank_vonMangoldt n
        _ ≤ D * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD0
  have hc := sign_maps_zeta_bounds.prime_ideal_zeta_sum_has_sum (K := M) Set.univ hs
  have hg : HasSum (fun n : ℕ => b n + (if n = 1 then C else 0)) ((∑' n, b n) + C) :=
    hbs.hasSum.add (hasSum_ite_eq 1 C)
  refine hasSum_le (fun n => ?_) hc hg
  rw [Set.sep_univ]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
        rw [Nat.cast_zero]
        exact Real.zero_rpow (by linarith)
      rw [h0, mul_zero]
      have := corollary_Q 0
      simp only [show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte, add_zero]
      exact this
    · have := corollary_Q 1
      simp only [↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one, hC]
      linarith
  · have hn1 : n ≠ 1 := by omega
    simp only [hn1, ↓reduceIte, add_zero, hb]
    have nonvanishing_log_representation : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have v_le_bound_expr := main_term_lower_bound (K := M) n
    unfold height_one_spectrum_count at v_le_bound_expr
    have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hns.le
    rw [le_div_iff₀ nonvanishing_log_representation]
    exact v_le_bound_expr

end prime_ideal_zeta_sum

end artin_l_frobenius

end invariant_function_structure
