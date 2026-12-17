module

public import Proofs.dedekind_zeta_continuation
public import Proofs.splitting_density_formula

@[expose] public section

namespace additive_combinatorics_sieve

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
noncomputable def ideal_norm_weight (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ totally_split_primes_set L then (n : ℝ) ^ (-(1 + ε)) else 0

noncomputable def prime_ideal_weight (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (splitting_count_number_field L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) else 0

theorem divisor_of_discriminant_not_in_set {n : ℕ} (hd : (n : ℤ) ∣ discr L) : n ∉ totally_split_primes_set L := by
  rintro ⟨_, h⟩
  simp [arith_frob_density, hd] at h

theorem ideal_norm_weight_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ ideal_norm_weight L ε n := by
  unfold ideal_norm_weight
  split_ifs <;> positivity

theorem ideal_norm_weight_summable {ε : ℝ} (hε : 0 < ε) : Summable (ideal_norm_weight L ε) := by
  refine Summable.of_nonneg_of_le (ideal_norm_weight_nonneg L ε) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1))
  unfold ideal_norm_weight
  split_ifs
  · exact le_rfl
  · positivity

theorem prime_weight_tprod_equals_prime_sum (ε : ℝ) :
    ((∑' n, prime_ideal_weight L ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (splitting_count_number_field L p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, prime_ideal_weight L ε n =
      ∑' p : Nat.Primes, (splitting_count_number_field L p : ℝ) * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by
        by_contra h
        simp only [Set.mem_ofPred_eq] at h
        exact hn (by simp [prime_ideal_weight, h]))]
    exact tsum_congr fun p => by simp [prime_ideal_weight, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

noncomputable def discriminant_prime_factors : Finset ℕ :=
  (discr L).natAbs.primeFactors

theorem mem_discriminant_prime_factors_iff {n : ℕ} : n ∈ discriminant_prime_factors L ↔ n.Prime ∧ (n : ℤ) ∣ discr L := by
  rw [discriminant_prime_factors, Nat.mem_primeFactors, Int.ofNat_dvd_left]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem prime_weight_decomposition [IsGalois ℚ L] (ε : ℝ) (n : ℕ) :
    prime_ideal_weight L ε n = Module.finrank ℚ L * ideal_norm_weight L ε n +
      if n ∈ discriminant_prime_factors L then prime_ideal_weight L ε n else 0 := by
  by_cases hD : n ∈ discriminant_prime_factors L
  · have hs := divisor_of_discriminant_not_in_set L ((mem_discriminant_prime_factors_iff L).1 hD).2
    simp [ideal_norm_weight, hs, hD]
  · simp only [hD, ↓reduceIte, add_zero]
    by_cases hp : n.Prime
    · have hd : ¬ (n : ℤ) ∣ discr L := fun h => hD ((mem_discriminant_prime_factors_iff L).2 ⟨hp, h⟩)
      simp only [prime_ideal_weight, hp, ↓reduceIte, splitting_density_of_prime L hp hd, ideal_norm_weight]
      split_ifs <;> simp
    · have hs : n ∉ totally_split_primes_set L := fun h => hp h.1
      simp [prime_ideal_weight, ideal_norm_weight, hp, hs]

theorem prime_weight_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ prime_ideal_weight L ε n := by
  unfold prime_ideal_weight
  split_ifs <;> positivity

theorem prime_weight_bounded_by_count {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    prime_ideal_weight L ε n ≤ splitting_count_number_field L n := by
  unfold prime_ideal_weight
  split_ifs with hp
  · have h1 : (n : ℝ) ^ (-(1 + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
    calc (splitting_count_number_field L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) ≤ (splitting_count_number_field L n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = splitting_count_number_field L n := mul_one _
  · exact Nat.cast_nonneg _

open scoped Classical in
theorem prime_weight_sum_decomposition [IsGalois ℚ L] {ε : ℝ} (hε : 0 < ε) :
    ∑' n, prime_ideal_weight L ε n =
      Module.finrank ℚ L * ∑' n, ideal_norm_weight L ε n + ∑ n ∈ discriminant_prime_factors L, prime_ideal_weight L ε n := by
  have hfin : ∀ n ∉ discriminant_prime_factors L,
      (if n ∈ discriminant_prime_factors L then prime_ideal_weight L ε n else 0) = 0 := fun n hn => by simp [hn]
  rw [tsum_congr (prime_weight_decomposition L ε), Summable.tsum_add ((ideal_norm_weight_summable L hε).mul_left _)
    (summable_of_ne_finset_zero hfin), tsum_mul_left, tsum_eq_sum hfin]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by simp [hn]

theorem main_term_log_asymptotic [IsGalois ℚ L] :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Module.finrank ℚ L * ∑' n, ideal_norm_weight L ε n - Real.log (1 / ε)| ≤ K := by
  obtain ⟨h, hh, heq⟩ := dedekind_zeta_analytic_continuation L
  set ρ : ℝ := ‖((dedekindZeta_residue L : ℝ) : ℂ)‖ with h_rho_def_2
  have hρ : ρ ≠ 0 := by
    rw [h_rho_def_2, Complex.norm_real]
    exact norm_ne_zero_iff.mpr (dedekindZeta_residue_ne_zero L)
  set K' : ℝ := ∑ n ∈ discriminant_prime_factors L, (splitting_count_number_field L n : ℝ) with hK'
  have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have term_dirryq : ContinuousAt h 1 :=
    (hh.differentiableAt (hopen.mem_nhds (show (1 : ℝ) / 2 < (1 : ℂ).re by
      rw [Complex.one_re]; norm_num))).continuousAt
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hw1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 1 < 1 + ε
      have : (0 : ℝ) < ε := hε
      linarith
  have hres := ((Real.continuousAt_log hρ).tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).comp hw1).norm)
  have h_ring_map_eval := (Metric.tendsto_nhds.mp hres) 1 one_pos
  have norm_le_one_2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h ((1 + ε : ℝ) : ℂ)‖ < ‖h 1‖ + 1 :=
    hw.eventually (term_dirryq.norm.eventually (eventually_lt_nhds (by linarith)))
  refine ⟨(|Real.log ρ| + 1) + (‖h 1‖ + 1) + K', ?_⟩
  filter_upwards [h_ring_map_eval, norm_le_one_2, self_mem_nhdsWithin] with ε hl hb hε
  have hε0 : (0 : ℝ) < ε := hε
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with h_w_def_2
  have hasFDeriv_re_of_hasDerivAt : 1 < w.re := by
    rw [h_w_def_2, Complex.ofReal_re]
    linarith
  set S := ∑' n, prime_ideal_weight L ε n with hS
  have hnorm : ‖dedekindZeta L w‖ = Real.exp (S + (h w).re) := by
    rw [heq w hasFDeriv_re_of_hasDerivAt, ← prime_weight_tprod_equals_prime_sum, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re]
  have h_cont_diff_log_norm : Real.log ‖dedekindZeta L w‖ = S + (h w).re := by
    rw [hnorm, Real.log_exp]
  have hpos : 0 < ‖dedekindZeta L w‖ := by
    rw [hnorm]
    exact Real.exp_pos _
  have hl' : |Real.log ε + Real.log ‖dedekindZeta L w‖ - Real.log ρ| < 1 := by
    have e : ‖(((1 + ε : ℝ) : ℂ) - 1) * dedekindZeta L w‖ = ε * ‖dedekindZeta L w‖ := by
      rw [norm_mul]
      congr 1
      rw [show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
    rw [← Real.log_mul hε0.ne' hpos.ne', ← e, ← Real.dist_eq]
    simpa [Function.comp_def, h_w_def_2] using hl
  have hD := prime_weight_sum_decomposition L hε0
  have hD0 : 0 ≤ ∑ n ∈ discriminant_prime_factors L, prime_ideal_weight L ε n :=
    Finset.sum_nonneg fun n _ => prime_weight_nonneg L ε n
  have hD1 : ∑ n ∈ discriminant_prime_factors L, prime_ideal_weight L ε n ≤ K' :=
    Finset.sum_le_sum fun n _ => prime_weight_bounded_by_count L hε0 n
  have continuous_dom_restrict : |(h w).re| ≤ ‖h 1‖ + 1 := (Complex.abs_re_le_norm _).trans hb.le
  have log_eps_dedekind_bound : |Real.log ε + Real.log ‖dedekindZeta L w‖| ≤ |Real.log ρ| + 1 := by
    have := abs_sub_abs_le_abs_sub (Real.log ε + Real.log ‖dedekindZeta L w‖) (Real.log ρ)
    linarith
  have v_le_bound_expr : Module.finrank ℚ L * ∑' n, ideal_norm_weight L ε n - Real.log (1 / ε) =
      (Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ discriminant_prime_factors L, prime_ideal_weight L ε n := by
    rw [h_cont_diff_log_norm, one_div, Real.log_inv, hS, hD]
    ring
  rw [v_le_bound_expr]
  calc |(Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ discriminant_prime_factors L, prime_ideal_weight L ε n|
      ≤ |Real.log ε + Real.log ‖dedekindZeta L w‖| + |(h w).re| +
          |∑ n ∈ discriminant_prime_factors L, prime_ideal_weight L ε n| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|Real.log ρ| + 1) + (‖h 1‖ + 1) + K' := by
        rw [abs_of_nonneg hD0]
        linarith

end additive_combinatorics_sieve
