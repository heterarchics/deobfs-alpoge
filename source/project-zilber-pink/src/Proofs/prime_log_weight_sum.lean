module

public import Proofs.log_prime_von_mangoldt

@[expose] public section

namespace additive_combinatorics_sieve

open Real Filter Topology

noncomputable def prime_log_weight (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then Real.log n * (n : ℝ) ^ (-(1 + ε)) else 0

theorem prime_log_weight_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ prime_log_weight ε n := by
  unfold prime_log_weight
  split_ifs with hn
  · exact mul_nonneg (Real.log_natCast_nonneg n) (by positivity)
  · exact le_rfl

theorem prime_log_weight_summable {ε : ℝ} (hε : 0 < ε) : Summable (prime_log_weight ε) := by
  have hs : Summable (fun n : ℕ => (2 / ε) * (n : ℝ) ^ (-(1 + ε / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (prime_log_weight_nonneg ε) (fun n => ?_) hs
  unfold prime_log_weight
  split_ifs with hn
  · have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn.pos
    have nonvanishing_log_representation : Real.log n ≤ (n :  ℝ) ^ (ε / 2) / (ε / 2) :=
      Real.log_le_rpow_div quadratic_form_real_part_nonnegativity.le (by linarith)
    calc Real.log n * (n : ℝ) ^ (-(1  + ε))
        ≤ (n : ℝ) ^ (ε / 2) / (ε /    2) * (n : ℝ) ^ (-(1 + ε)) :=
          mul_le_mul_of_nonneg_right  nonvanishing_log_representation (by positivity)
      _ = (2 / ε) * (n : ℝ) ^ (-(1    + ε / 2)) := by
          have e : (n : ℝ) ^ (ε /     2) * (n : ℝ) ^ (-(1 + ε)) = (n : ℝ) ^ (-(1 + ε / 2)) := by
            rw [← Real.rpow_add quadratic_form_real_part_nonnegativity]
            ring_nf
          rw [← e]
          ring
  · positivity

theorem prime_log_weight_prime_sum (ε : ℝ) :
    ((∑' n, prime_log_weight ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, prime_log_weight ε n = ∑' p : Nat.Primes, Real.log p * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by by_contra h; exact hn (by simp only [Set.mem_ofPred_eq] at h; simp [prime_log_weight, h]))]
    exact tsum_congr fun p => by simp [prime_log_weight, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

theorem prime_log_weight_bound_near_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑' n, prime_log_weight ε n ≤ C / ε := by
  obtain ⟨h, hh, hsum⟩ := prime_log_sum_formula
  obtain ⟨R, hR, hR'⟩ := log_deriv_zeta_partial_fraction_at_one
  set K := ‖R 1 - h 1‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hc : ContinuousAt (fun w => R w - h w) 1 :=
    hR.continuousAt.sub (hh 1 (by norm_num)).continuousAt
  have box_extension_bound : ∀ᶠ w in 𝓝 (1 : ℂ), ‖R w - h w‖ < K :=
    hc.norm.eventually (eventually_lt_nhds (by linarith))
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Set.mem_compl_singleton_iff, Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
      have : (0 : ℝ) < ε := hε
      linarith
  refine ⟨1 + K, by positivity, ?_⟩
  filter_upwards [hw.eventually (hR'.and (box_extension_bound.filter_mono nhdsWithin_le_nhds)),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε ⟨heq, hb⟩ hε epsilon_minus_one_mem
  have hε0 : (0 : ℝ) < ε := hε
  have epsilon_n_eq_one : ε < 1 := epsilon_minus_one_mem
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with h_w_def_2
  have hasFDeriv_re_of_hasDerivAt : 1 < w.re := by
    rw [h_w_def_2, Complex.ofReal_re]
    linarith
  have h_wm_formula : w - 1 = (ε : ℂ) := by
    rw [h_w_def_2]
    push_cast
    ring
  have key : ((∑' n, prime_log_weight ε n : ℝ) : ℂ) = 1 / (ε : ℂ) + (R w - h w) := by
    rw [prime_log_weight_prime_sum, hsum w hasFDeriv_re_of_hasDerivAt, heq, h_wm_formula]
    ring
  have hinv : ‖1 / (ε : ℂ)‖ = 1 / ε := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  calc ∑' n, prime_log_weight ε n ≤ ‖((∑' n, prime_log_weight ε n : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
    _ = ‖1 / (ε : ℂ) + (R w - h w)‖ := by rw [key]
    _ ≤ ‖1 / (ε : ℂ)‖ + ‖R w - h w‖ := norm_add_le _ _
    _ ≤ 1 / ε + K := by rw [hinv]; exact add_le_add_right hb.le _
    _ ≤ (1 + K) / ε := by
        rw [add_div]
        refine add_le_add_right ((le_div_iff₀ hε0).mpr ?_) _
        nlinarith

end additive_combinatorics_sieve
