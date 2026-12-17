import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.height_one_spectrum_norm
import Proofs.dedekind_zeta_ideal_counts

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace spectrum_fiber_properties

noncomputable def height_one_spectrum_count (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}.ncard : ℝ)

variable {K : Type} [Field K] [NumberField K]

private lemma height_one_norm_bound (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := abs_norm_is_prime_power v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private noncomputable def higher_power_log_contribution (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma higher_power_contribution_nonneg (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ higher_power_log_contribution n v := by
  unfold higher_power_log_contribution
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma log_sum_split_first_and_higher (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + higher_power_log_contribution n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold higher_power_log_contribution
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma chebyshev_function_as_ideal_sum (n : ℕ) :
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

private lemma count_ideals_filter_by_norm (n : ℕ) (B : ℕ) (hB : n ≤ B) :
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

private lemma chebyshev_decomposition_main (n : ℕ) :
    ideal_power_sum_real K n = height_one_spectrum_count K n * Real.log n +
      ∑ v ∈ (finite_height_one_spectrum_bounded_norm (K := K) n).toFinset, higher_power_log_contribution n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold ideal_power_sum_real higher_power_log_contribution
    simp
  rw [chebyshev_function_as_ideal_sum, Finset.sum_congr rfl (fun v _ => log_sum_split_first_and_higher n hn v),
    Finset.sum_add_distrib, count_ideals_filter_by_norm n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem ideal_count_zero_and_one : height_one_spectrum_count K 0 = 0 ∧ height_one_spectrum_count K 1 = 0 := by
  have key : ∀ n : ℕ, n < 2 → height_one_spectrum_count K n = 0 := by
    intro n hn
    unfold height_one_spectrum_count
    have : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := height_one_norm_bound v
      omega
    rw [this, Set.ncard_empty, Nat.cast_zero]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

theorem chebyshev_minus_main_term_bounds (n : ℕ) :
    0 ≤ ideal_power_sum_real K n - height_one_spectrum_count K n * Real.log n ∧
      ideal_power_sum_real K n - height_one_spectrum_count K n * Real.log n ≤
        Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  constructor
  · rw [chebyshev_decomposition_main n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun v _ => higher_power_contribution_nonneg n v
  · have h1 : 0 ≤ height_one_spectrum_count K n * Real.log n :=
      mul_nonneg (by unfold height_one_spectrum_count; positivity) (Real.log_natCast_nonneg n)
    linarith [le_finrank_vonMangoldt (K := K) n]

theorem chebyshev_at_prime (p : ℕ) (hp : p.Prime) :
    ideal_power_sum_real K p = height_one_spectrum_count K p * Real.log p := by
  rw [chebyshev_decomposition_main p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), higher_power_log_contribution p v = 0 := by
    intro v
    unfold higher_power_log_contribution
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

theorem ideal_count_partial_sum_equals_counting_function (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, height_one_spectrum_count K n = (height_one_spectrum_counting (K := K) Set.univ x : ℝ) := by
  classical
  set S := (finite_height_one_spectrum_bounded_norm (K := K) ⌊x⌋₊).toFinset with hS
  have hc : height_one_spectrum_counting (K := K) Set.univ x = S.card := by
    unfold height_one_spectrum_counting
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hS, Set.Finite.coe_toFinset]
    exact (Nat.le_floor_iff hx).symm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [count_ideals_filter_by_norm n ⌊x⌋₊ (Finset.mem_Iic.mp hn)]
  · intro v boolean_component_weight
    have hv' : v ∈ S := Finset.mem_coe.mp boolean_component_weight
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv')

end spectrum_fiber_properties

end invariant_function_structure
