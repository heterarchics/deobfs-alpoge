import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.height_one_spectrum_norm
import Proofs.dedekind_zeta_ideal_counts
import Proofs.artin_l_function_characters

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma height_one_ideal_norm_at_least_two_artin_l_function_frobenius (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := spectrum_fiber_properties.abs_norm_is_prime_power v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

open scoped Classical in
private lemma galois_expansion_of (σ : Gal(L/K)) (n : ℕ) :
    weighted_prime_power_log_sum σ n = ∑ v ∈ (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold weighted_prime_power_log_sum
  apply finsum_eq_sum_of_support_subset
  intro v boolean_component_weight
  rw [Function.mem_support] at boolean_component_weight
  obtain ⟨k, hk, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at kernel_nonzero with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h.1
  · exact absurd rfl kernel_nonzero

private lemma expansion_of (n : ℕ) :
    spectrum_fiber_properties.ideal_power_sum_real K n = ∑ v ∈ (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold spectrum_fiber_properties.ideal_power_sum_real
  apply finsum_eq_sum_of_support_subset
  intro v boolean_component_weight
  rw [Function.mem_support] at boolean_component_weight
  obtain ⟨k, hk, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at kernel_nonzero with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl kernel_nonzero

open scoped Classical in
private lemma counting_function_as_cardinality (σ : Gal(L/K)) (n B : ℕ) (hB : n ≤ B) :
    (count_ideals_with_norm_n σ n : ℝ) = (((spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) B).toFinset.filter
      (fun v => v ∈ arith_frob_set σ ∧ Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold count_ideals_with_norm_n
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, Finset.coe_filter,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 ▸ hB, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩

open scoped Classical in
private lemma split_first_term_from_log_sum (σ : Gal(L/K)) (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if v ∈ arith_frob_set σ ∧ Ideal.absNorm v.asIdeal = n then Real.log n else 0) +
      ∑ k ∈ Finset.Ioc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons]
  congr 1
  simp only [pow_one, exists_eq_left]
  split_ifs with h1 h2 h2
  · rw [h1.1]
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

theorem nonneg_artin_l_function_frobenius_3 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ weighted_prime_power_log_sum σ n := by
  unfold weighted_prime_power_log_sum
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem at_prime (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    weighted_prime_power_log_sum σ p = (count_ideals_with_norm_n σ p : ℝ) * Real.log p := by
  classical
  rw [galois_expansion_of, counting_function_as_cardinality σ p p le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [split_first_term_from_log_sum σ p hp.one_lt.le v]
  have : (∑ k ∈ Finset.Ioc 1 p,
      if Ideal.absNorm v.asIdeal ^ k = p ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h.1 ▸ hp)
      omega
    · rfl
  rw [this, add_zero]

theorem counting_times_log_lower_bound (σ : Gal(L/K)) (n : ℕ) :
    (count_ideals_with_norm_n σ n : ℝ) * Real.log n ≤ weighted_prime_power_log_sum σ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using nonneg_artin_l_function_frobenius_3 σ 0
  rw [galois_expansion_of, counting_function_as_cardinality σ n n le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [split_first_term_from_log_sum σ n hn v]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem upper_bound_by_artin_l_function_frobenius (σ : Gal(L/K)) (n : ℕ) :
    weighted_prime_power_log_sum σ n ≤ spectrum_fiber_properties.ideal_power_sum_real K n := by
  classical
  rw [galois_expansion_of, expansion_of]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem galois_count_times_von_mangoldt_bound (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * weighted_prime_power_log_sum σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n := by
  have h1 := upper_bound_by_artin_l_function_frobenius σ n
  have h2 := spectrum_fiber_properties.le_finrank_vonMangoldt (K := K) n
  have hG : (Nat.card Gal(L/K) : ℝ) = Module.finrank K L := by
    rw [IsGalois.card_aut_eq_finrank]
  have hfr : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ K * Module.finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [hG, hfr]
  calc (Module.finrank K L : ℝ) * weighted_prime_power_log_sum σ n
      ≤ Module.finrank K L * (Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by ring

private lemma ideal_norm_le_real_iff_floor (v : HeightOneSpectrum (𝓞 K)) (x : ℝ) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ x ↔ Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊ := by
  rcases le_or_gt 0 x with hx | hx
  · exact (Nat.le_floor_iff hx).symm
  · have h2 := height_one_ideal_norm_at_least_two_artin_l_function_frobenius v
    rw [Nat.floor_of_nonpos hx.le]
    constructor
    · intro h
      have : (0 : ℝ) ≤ Ideal.absNorm v.asIdeal := Nat.cast_nonneg _
      linarith
    · intro h
      omega

theorem counting_sum_equals_partial_sum (σ : Gal(L/K)) (x : ℝ) :
    (height_one_spectrum_counting (arith_frob_set σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (count_ideals_with_norm_n σ n : ℝ) := by
  classical
  set S := (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) ⌊x⌋₊).toFinset.filter (fun v => v ∈ arith_frob_set σ)
    with hS
  have hc : height_one_spectrum_counting (arith_frob_set σ) x = S.card := by
    unfold height_one_spectrum_counting
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, hS, Finset.coe_filter,
      Set.Finite.mem_toFinset, ideal_norm_le_real_iff_floor]
    exact and_comm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [counting_function_as_cardinality σ n ⌊x⌋₊ (Finset.mem_Iic.mp hn), hS, Finset.filter_filter]
  · intro v boolean_component_weight
    have hv' : v ∈ S := Finset.mem_coe.mp boolean_component_weight
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv'.1)

end

end artin_l_function_frobenius
end invariant_function_structure
