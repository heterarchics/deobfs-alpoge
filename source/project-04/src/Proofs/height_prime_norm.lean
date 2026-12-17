module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem log_radix_eq_sum_prime_factors_log (n : ℕ) : log (radical_diophantine_approximation_height_bounds n) = ∑ l ∈ n.primeFactors, log l := by
  rw [radical_diophantine_approximation_height_bounds, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hl).ne_zero]

theorem sum_prime_logs_le_log_m {m : ℕ} (hm : m ≠ 0) (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ l ∣ m) :
    ∑ l ∈ P, log l ≤ log m := by
  have hdvd : ∏ l ∈ P, l ∣ m :=
    Finset.prod_primes_dvd m (fun l hl => (hP l hl).1.prime) fun l hl => (hP l hl).2
  rw [← Real.log_prod fun l hl => Nat.cast_ne_zero.2 (hP l hl).1.ne_zero, ← Nat.cast_prod]
  refine Real.log_le_log ?_ ?_
  · exact_mod_cast Finset.prod_pos fun l hl => (hP l hl).1.pos
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd

variable {F : Type} [Field F] [NumberField F]

private lemma height_one_spectrum_absnorm_nonneg (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

theorem height_function_nonneg_j_invariant_torsion (x : F) : 0 ≤ j_point_height x := by
  unfold j_point_height
  exact div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => height_one_spectrum_absnorm_nonneg v)
    (Nat.cast_nonneg _)

private lemma abs_norm_of_principal_ideal (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 F)}) = n ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private lemma prime_ideal_norm_is_prime_power {v : HeightOneSpectrum (𝓞 F)} {l : ℕ} (hl : l.Prime)
    (hlv : (l : 𝓞 F) ∈ v.asIdeal) : ∃ k, 0 < k ∧ Ideal.absNorm v.asIdeal = l ^ k := by
  have hdvd : Ideal.absNorm v.asIdeal ∣ l ^ finrank ℚ F := by
    rw [← abs_norm_of_principal_ideal]
    exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hlv)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl).mp hdvd
  refine ⟨k, Nat.pos_of_ne_zero fun transition_matrix_existence => ?_, hk⟩
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, transition_matrix_existence, pow_zero] at h1
  exact lt_irrefl _ h1

theorem height_bound_by_prime_sum (x : F) (P : Finset ℕ)
    (hP : ∀ l ∈ P, l.Prime ∧ ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F x) :
    ∑ l ∈ P, log l ≤ finrank ℚ F * j_point_height x := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · simpa using mul_nonneg (Nat.cast_nonneg (finrank ℚ F)) (height_function_nonneg_j_invariant_torsion x)
  have : Nonempty (HeightOneSpectrum (𝓞 F)) := ⟨(hP l₀ hl₀).2.choose⟩
  choose! V hs_witness h_choose_v using fun l hl => (hP l hl).2
  have hfin := HeightOneSpectrum.Support.finite (R := 𝓞 F) x
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have delta_bound_hypothesis : (finrank ℚ F : ℝ) * j_point_height x =
      ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [j_point_height, mul_div_cancel₀ _ hd]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  rw [delta_bound_hypothesis]
  have hinj : Set.InjOn V P := by
    intro l hl l' hl' h
    obtain ⟨k, hk, hkv⟩ := prime_ideal_norm_is_prime_power (hP l hl).1 (hs_witness l hl)
    obtain ⟨k', -, h_prime_power⟩ := prime_ideal_norm_is_prime_power (hP l' hl').1 (hs_witness l' hl')
    rw [h, h_prime_power] at hkv
    have hdvd : l ∣ l' ^ k' := hkv ▸ dvd_pow_self l hk.ne'
    exact (Nat.prime_dvd_prime_iff_eq (hP l hl).1 (hP l' hl').1).mp
      ((hP l hl).1.dvd_of_dvd_pow hdvd)
  calc ∑ l ∈ P, log (l : ℝ) ≤ ∑ l ∈ P, log (Ideal.absNorm (V l).asIdeal : ℝ) := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨k, hk, hkv⟩ := prime_ideal_norm_is_prime_power (hP l hl).1 (hs_witness l hl)
        refine Real.log_le_log (by exact_mod_cast (hP l hl).1.pos) ?_
        rw [hkv]
        exact_mod_cast Nat.le_self_pow hk.ne' l
    _ = ∑ v ∈ P.image V, log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun v fatou_component => ?_) fun v _ _ =>
          height_one_spectrum_absnorm_nonneg v
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 fatou_component
        exact hfin.mem_toFinset.2 (h_choose_v l hl)

private lemma w_nonneg_iff_valuation_le_one {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    (y : L) : 0 ≤ valuation_log_at w y ↔ w.valuation L y ≤ 1 := by
  unfold valuation_log_at
  by_cases hy : w.valuation L y = 0
  · simp [hy]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hy, WithZero.exp_zero]

theorem nonneg_under_ring_hom {L : Type} [Field L] [NumberField L] (a : F →+* L) {x : F}
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hw : w.valuation L (l : L) < 1)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F x ≤ 1) :
    0 ≤ valuation_log_at w (a x) := by
  let _ : Algebra F L := a.toAlgebra
  let v : HeightOneSpectrum (𝓞 F) :=
    { asIdeal := Ideal.under (𝓞 F) w.asIdeal
      isPrime := inferInstance
      ne_bot := Ideal.under_ne_bot (𝓞 F) w.ne_bot }
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have h_log_height_8 : (l : 𝓞 L) ∈ w.asIdeal := by
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    exact_mod_cast hw
  have hlv : (l : 𝓞 F) ∈ v.asIdeal := by
    show (l : 𝓞 F) ∈ Ideal.comap (algebraMap (𝓞 F) (𝓞 L)) w.asIdeal
    rw [Ideal.mem_comap, map_natCast]
    exact h_log_height_8
  rw [w_nonneg_iff_valuation_le_one, show a x = algebraMap F L x from rfl,
    ← HeightOneSpectrum.valuation_liesOver L v w x]
  exact pow_le_one' (h v hlv) _

end valuation_height_bounds_4.entropy_structure
