import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.hecke_lseries_bounds
import Proofs.dedekind_zeta_ideal_counts
import Proofs.height_one_spectrum_norm

namespace invariant_function_structure
namespace smooth_sum_bound_property

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex Filter Topology

noncomputable section

open scoped Classical

private def slice_by_fixed_q (a : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else a n / (n : ℝ) ^ t

private lemma ls_series_term_complex_cast (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    LSeries.term (fun n ↦ (a n : ℂ)) (t : ℂ) n = ((slice_by_fixed_q a t n : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [slice_by_fixed_q]
  · rw [LSeries.term_of_ne_zero hn, slice_by_fixed_q, if_neg hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n)]
    norm_cast

private lemma ls_series_as_tsum (a : ℕ → ℝ) (t : ℝ) :
    LSeries (fun n ↦ (a n : ℂ)) (t : ℂ) = ((∑' n, slice_by_fixed_q a t n : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  exact tsum_congr (fun n ↦ ls_series_term_complex_cast a t n)

private lemma dedekind_zeta_norm_formula (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 1 < t) :
    ‖dedekindZeta K t‖ =
      Real.exp (∑' n, slice_by_fixed_q (fun n ↦ spectrum_fiber_properties.ideal_power_sum_real K n / Real.log n) t n) := by
  rw [spectrum_fiber_properties.dedekind_zeta_log_formula (by simpa using ht)]
  have hf : (fun n : ℕ ↦ (spectrum_fiber_properties.ideal_power_sum_real K n : ℂ) / (Real.log n : ℂ)) =
      fun n ↦ ((spectrum_fiber_properties.ideal_power_sum_real K n / Real.log n : ℝ) : ℂ) := by
    funext n; push_cast; rfl
  rw [hf, ls_series_as_tsum, Complex.norm_exp_ofReal]

private lemma log_coefficient_upper_bound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    spectrum_fiber_properties.ideal_power_sum_real K n / Real.log n ≤ spectrum_fiber_properties.ideal_power_sum_real K n / Real.log 2 := by
  have h0 := spectrum_fiber_properties.nonneg_dedekind_zeta_ideal_counts (K := K) n
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : Real.log n = 0 := by
      interval_cases n <;> simp
    rw [this, div_zero]
    exact div_nonneg h0 linear_le_tower.le
  · exact div_le_div_of_nonneg_left h0 linear_le_tower (Real.log_le_log two_pos (by exact_mod_cast hn))

private lemma dedekind_zeta_series_summable (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 1 < t) :
    Summable (slice_by_fixed_q (fun n ↦ spectrum_fiber_properties.ideal_power_sum_real K n / Real.log n) t) := by
  have hs : Summable (slice_by_fixed_q (fun n ↦ spectrum_fiber_properties.ideal_power_sum_real K n) t) := by
    have h1 := spectrum_fiber_properties.dedekind_coeff_summable (K := K) (s := (t : ℂ)) (by simpa using ht)
    unfold LSeriesSummable at h1
    rw [show LSeries.term (fun n ↦ (spectrum_fiber_properties.ideal_power_sum_real K n : ℂ)) (t : ℂ) =
      fun n ↦ ((slice_by_fixed_q (fun n ↦ spectrum_fiber_properties.ideal_power_sum_real K n) t n : ℝ) : ℂ) from
        funext (ls_series_term_complex_cast _ t)] at h1
    exact Complex.summable_ofReal.mp h1
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hs.div_const (Real.log 2))
  · unfold slice_by_fixed_q
    split_ifs
    · exact le_rfl
    · exact div_nonneg (div_nonneg (spectrum_fiber_properties.nonneg_dedekind_zeta_ideal_counts (K := K) n)
        (Real.log_natCast_nonneg n)) (Real.rpow_nonneg (Nat.cast_nonneg n) t)
  · unfold slice_by_fixed_q
    split_ifs
    · simp
    · rw [div_right_comm (spectrum_fiber_properties.ideal_power_sum_real K n) ((n : ℝ) ^ t)]
      exact div_le_div_of_nonneg_right (log_coefficient_upper_bound K n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) t)

private lemma height_one_norm_bound (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, he⟩ := spectrum_fiber_properties.abs_norm_is_prime_power v
  rw [he]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private lemma log_sum_over_n_pow_t_bound (N n : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 1 ≤ t) (hn : n ≠ 0) :
    (∑ k ∈ Finset.Icc 1 n, if N ^ k = n then Real.log N else 0) / Real.log n / (n : ℝ) ^ t ≤
      if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0 := by
  by_cases hr : n ∈ Set.range (fun k : ℕ ↦ N ^ k)
  · rw [if_pos hr]
    obtain ⟨k₀, hk₀⟩ := hr
    subst hk₀
    beta_reduce at hn ⊢
    have hinj := Nat.pow_right_injective hN
    have key : ∀ k : ℕ, (N ^ k = N ^ k₀ ↔ k = k₀) := fun k ↦ ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
    have log_bound_26 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hsum : (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) ≤
        Real.log N := by
      simp only [key]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact log_bound_26
    have sum_abs_nonneg : 0 ≤ (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) :=
      Finset.sum_nonneg fun k _ ↦ by split_ifs <;> simp [log_bound_26]
    have hpos : (0 : ℝ) < ((N ^ k₀ : ℕ) : ℝ) := by
      have : 0 < N ^ k₀ := Nat.pos_of_ne_zero hn
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos k₀ with rfl | hk
    · simp
    · have hle : Real.log N ≤ Real.log ((N ^ k₀ : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
          (by exact_mod_cast Nat.le_self_pow hk.ne' N)
      have h1 : (∑ k ∈ Finset.Icc 1 (N ^ k₀), if N ^ k = N ^ k₀ then Real.log N else 0) /
          Real.log ((N ^ k₀ : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (hsum.trans hle) (Real.log_natCast_nonneg _)
      have h2 : ((N ^ k₀ : ℕ) : ℝ) ≤ ((N ^ k₀ : ℕ) : ℝ) ^ t := by
        calc ((N ^ k₀ : ℕ) : ℝ) = ((N ^ k₀ : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) ht
      calc _ ≤ 1 / ((N ^ k₀ : ℕ) : ℝ) ^ t :=
            div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hpos.le t)
        _ ≤ 1 / ((N ^ k₀ : ℕ) : ℝ) := one_div_le_one_div_of_le hpos h2
  · rw [if_neg hr, Finset.sum_eq_zero (fun k _ ↦ if_neg (fun h ↦ hr ⟨k, h⟩))]
    simp

private lemma summable_inverse_powers_of_N (N : ℕ) (hN : 2 ≤ N) :
    Summable (fun n : ℕ ↦ if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) := by
  have hinj : Function.Injective (fun k : ℕ ↦ N ^ k) := Nat.pow_right_injective hN
  refine (hinj.summable_iff (f := fun n : ℕ ↦
    if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) (fun x hx ↦ if_neg hx)).mp ?_
  have h_sum_elim_eq : (fun n : ℕ ↦ if n ∈ Set.range (fun k : ℕ ↦ N ^ k) then 1 / (n : ℝ) else 0) ∘
      (fun k : ℕ ↦ N ^ k) = fun k ↦ (1 / (N : ℝ)) ^ k := by
    funext k
    simp only [Function.comp_apply]
    rw [if_pos ⟨k, rfl⟩]
    push_cast
    rw [one_div_pow]
  rw [h_sum_elim_eq]
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  exact summable_geometric_of_lt_one (by positivity) ((div_lt_one valuation_bound_submodule_2).mpr hN1)

private def energy_minus_max_def (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) : ℝ :=
  ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private def counting_indicator_finite (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (n : ℕ) : ℝ :=
  ∑ v ∈ S, if n ∈ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) then 1 / (n : ℝ) else 0

private lemma summable_counting_indicator_finite (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Summable (counting_indicator_finite K S) := by
  unfold counting_indicator_finite
  exact summable_sum fun v _ ↦ summable_inverse_powers_of_N _ (height_one_norm_bound K v)

private lemma invariant_nonneg (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) : 0 ≤ energy_minus_max_def K S n :=
  Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private lemma dirichlet_term_nonneg (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ) (n : ℕ) :
    0 ≤ slice_by_fixed_q (fun n ↦ energy_minus_max_def K S n / Real.log n) t n := by
  unfold slice_by_fixed_q
  split_ifs
  · exact le_rfl
  · exact div_nonneg (div_nonneg (invariant_nonneg K S n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) t)

private lemma dirichlet_term_le_indicator (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ) (ht : 1 ≤ t) (n : ℕ) :
    slice_by_fixed_q (fun n ↦ energy_minus_max_def K S n / Real.log n) t n ≤ counting_indicator_finite K S n := by
  unfold slice_by_fixed_q
  split_ifs with hn
  · exact Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity
  · unfold energy_minus_max_def counting_indicator_finite
    beta_reduce
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_le_sum fun v _ ↦ log_sum_over_n_pow_t_bound _ n (height_one_norm_bound K v) t ht hn


private lemma def_reindex_slice (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ n : ℕ, d * (spectrum_fiber_properties.ideal_power_sum_real K n - energy_minus_max_def K S n) ≤ spectrum_fiber_properties.ideal_power_sum_real M n)
    (t : ℝ) (ht : 1 < t) :
    d * (∑' n, slice_by_fixed_q (fun n ↦ spectrum_fiber_properties.ideal_power_sum_real K n / Real.log n) t n) - d * ∑' n, counting_indicator_finite K S n ≤
      ∑' n, slice_by_fixed_q (fun n ↦ spectrum_fiber_properties.ideal_power_sum_real M n / Real.log n) t n := by
  have hK := dedekind_zeta_series_summable K t ht
  have hM := dedekind_zeta_series_summable M t ht
  have hE : Summable (slice_by_fixed_q (fun n ↦ energy_minus_max_def K S n / Real.log n) t) :=
    Summable.of_nonneg_of_le (dirichlet_term_nonneg K S t) (dirichlet_term_le_indicator K S t ht.le) (summable_counting_indicator_finite K S)
  have hb_applied := hasSum_le (dirichlet_term_le_indicator K S t ht.le) hE.hasSum (summable_counting_indicator_finite K S).hasSum
  have log_height_bound : ∀ n, d * (slice_by_fixed_q (fun n ↦ spectrum_fiber_properties.ideal_power_sum_real K n / Real.log n) t n -
      slice_by_fixed_q (fun n ↦ energy_minus_max_def K S n / Real.log n) t n) ≤
      slice_by_fixed_q (fun n ↦ spectrum_fiber_properties.ideal_power_sum_real M n / Real.log n) t n := by
    intro n
    unfold slice_by_fixed_q
    split_ifs with hn
    · simp
    · calc d * (spectrum_fiber_properties.ideal_power_sum_real K n / Real.log n / (n : ℝ) ^ t -
            energy_minus_max_def K S n / Real.log n / (n : ℝ) ^ t) =
            d * (spectrum_fiber_properties.ideal_power_sum_real K n - energy_minus_max_def K S n) / Real.log n / (n : ℝ) ^ t := by ring
        _ ≤ spectrum_fiber_properties.ideal_power_sum_real M n / Real.log n / (n : ℝ) ^ t :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h n)
            (Real.log_natCast_nonneg n)) (Real.rpow_nonneg (Nat.cast_nonneg n) t)
  have hsum := hasSum_le log_height_bound ((hK.hasSum.sub hE.hasSum).mul_left d) hM.hasSum
  have hmul := mul_le_mul_of_nonneg_left hb_applied hd
  rw [mul_sub] at hsum
  linarith

private lemma dedekind_zeta_residue_limit (L : Type) [Field L] [NumberField L] :
    Tendsto (fun s : ℝ ↦ (s - 1) * ‖dedekindZeta L s‖) (𝓝[>] 1) (𝓝 (dedekindZeta_residue L)) := by
  have h1 := (tendsto_sub_one_mul_dedekindZeta_nhdsGT L).norm
  rw [Complex.norm_of_nonneg (dedekindZeta_residue_pos L).le] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) < s := hs
  have hc : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, hc, Complex.norm_of_nonneg (by linarith)]

theorem counting_inequality_implies_trivial_extension (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (h : ∀ n : ℕ, (Module.finrank K M : ℝ) * (spectrum_fiber_properties.ideal_power_sum_real K n -
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      spectrum_fiber_properties.ideal_power_sum_real M n) :
    Module.finrank K M = 1 := by
  have moller_column_decomposition : 0 < Module.finrank K M := Module.finrank_pos
  by_contra kernel_nonzero_2
  obtain ⟨C, hC, hineq⟩ : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 < t →
      C * ‖dedekindZeta K t‖ ^ Module.finrank K M ≤ ‖dedekindZeta M t‖ := by
    refine ⟨Real.exp (-((Module.finrank K M : ℝ) * ∑' n, counting_indicator_finite K S n)), Real.exp_pos _,
      fun t ht ↦ ?_⟩
    rw [dedekind_zeta_norm_formula K t ht, dedekind_zeta_norm_formula M t ht, ← Real.exp_nat_mul,
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [def_reindex_slice K M S _ (Nat.cast_nonneg _) h t ht])
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank K M = m + 2 := ⟨Module.finrank K M - 2, by omega⟩
  rw [hm] at hineq
  have hA : Tendsto (fun s : ℝ ↦ C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2)) (𝓝[>] 1)
      (𝓝 (C * dedekindZeta_residue K ^ (m + 2))) := ((dedekind_zeta_residue_limit K).pow _).const_mul _
  have hB : Tendsto (fun s : ℝ ↦ (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖)) (𝓝[>] 1)
      (𝓝 (0 * dedekindZeta_residue M)) := by
    refine Tendsto.mul ?_ (dedekind_zeta_residue_limit M)
    have hc : Continuous (fun s : ℝ ↦ (s - 1) ^ (m + 1)) := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa using this
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2) ≤
      (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (1 : ℝ) < s := hs
    have h0 : 0 ≤ (s - 1) ^ (m + 2) := pow_nonneg (by linarith) _
    calc C * ((s - 1) * ‖dedekindZeta K s‖) ^ (m + 2) =
          (s - 1) ^ (m + 2) * (C * ‖dedekindZeta K s‖ ^ (m + 2)) := by rw [mul_pow]; ring
      _ ≤ (s - 1) ^ (m + 2) * ‖dedekindZeta M s‖ := mul_le_mul_of_nonneg_left (hineq s hs') h0
      _ = (s - 1) ^ (m + 1) * ((s - 1) * ‖dedekindZeta M s‖) := by ring
  have hle := le_of_tendsto_of_tendsto hA hB homogeneous_form_eval_diophantine_approximation_main_2
  have hpos : 0 < C * dedekindZeta_residue K ^ (m + 2) :=
    mul_pos hC (pow_pos (dedekindZeta_residue_pos K) _)
  rw [zero_mul] at hle
  linarith

end

end smooth_sum_bound_property
end invariant_function_structure
