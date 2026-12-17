module
public import Proofs.modular_invariant_axioms
public import Proofs.valuation_height_properties

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma height_one_spectrum_prime_bound_valuation_height_bounds_5_2 {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧
      Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hN : Ideal.absNorm v.asIdeal ≠ 0 :=
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem _
  rw [← Nat.prod_primeFactorsList hN, Nat.cast_list_prod, ← Multiset.prod_coe,
    v.isPrime.multiset_prod_mem_iff_exists_mem] at hmem
  obtain ⟨a, ha, hav⟩ := hmem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
  refine ⟨q, Nat.prime_of_mem_primeFactorsList hq, hav, ?_⟩
  exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hq).pos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.dvd_of_mem_primeFactorsList hq))

theorem finite_prime_set_height_bound {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), valuation_log_at v x ≠ 0 → ∃ l ∈ S, (l : 𝓞 K) ∈ v.asIdeal) ∧
      ∑ l ∈ S, Real.log l ≤ 2 * finrank ℚ K * ht x := by
  classical
  choose p hp h_selector_def nonvanishing_log_representation using height_one_spectrum_prime_bound_valuation_height_bounds_5_2 (K := K)
  refine ⟨(support_finset x).image p, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hl
    exact hp v
  · intro v boolean_component_weight
    refine ⟨p v, Finset.mem_image_of_mem _ ((mem_support_iff_valuation_ne_one hx).mpr fun h1 ↦ boolean_component_weight ?_), h_selector_def v⟩
    simp [valuation_log_at, h1]
  · have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
    calc ∑ l ∈ (support_finset x).image p, Real.log l
        ≤ ∑ v ∈ support_finset x, Real.log (p v) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
      _ ≤ ∑ v ∈ support_finset x, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ nonvanishing_log_representation v
      _ = finrank ℚ K * sum_log_abs_norm_valuation_height_bounds_5 (support_finset x) := by
          rw [sum_log_abs_norm_valuation_height_bounds_5, mul_div_cancel₀ _ hd.ne']
      _ ≤ finrank ℚ K * (2 * ht x) :=
          mul_le_mul_of_nonneg_left (support_sum_le_two_height x) hd.le
      _ = 2 * finrank ℚ K * ht x := by ring

end valuation_height_bounds_4
