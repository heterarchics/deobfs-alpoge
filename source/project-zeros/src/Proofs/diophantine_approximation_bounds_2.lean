module
public import Proofs.box_lift_integral_sums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem integral_bound_on_interval {f : ℝ → ℝ} {lo hi c : ℝ} (hlo : 0 < lo)
    (h0 : ∀ μ, 0 < μ → 0 ≤ f μ) (hf : ∀ μ, 0 < μ → f μ ≤ (Set.Icc lo hi).indicator (fun _ => c) μ) :
    ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ c * max (hi - lo) 0 := by
  have hint : Integrable ((Set.Icc lo hi).indicator (fun _ : ℝ => c)) (volume.restrict (Set.Ioi 0)) :=
    (integrable_indicator_iff measurableSet_Icc).2
      ((continuous_const.integrableOn_Icc (μ := volume)).mono subset_rfl Measure.restrict_le_self)
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun _ => c) μ :=
        integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => h0 μ hμ) hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => hf μ hμ)
    _ = c * max (hi - lo) 0 := by
        rw [setIntegral_indicator measurableSet_Icc,
          Set.inter_eq_right.2 (show Set.Icc lo hi ⊆ Set.Ioi 0 from fun μ hμ => lt_of_lt_of_le hlo hμ.1), setIntegral_const, Real.volume_real_Icc,
          smul_eq_mul, mul_comm]

theorem integral_a_sq_over_mu_le_one (a : ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ μ, a μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (h_weighted_sum_eq : hi ≤ 19 / 10 * lo) (hle : ∀ μ, a μ ≤ 1) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) * a μ / μ ≤ 1 := by
  have h := integral_bound_on_interval (f := fun μ => (a μ : ℝ) * a μ / μ) (lo := lo) (hi := hi) (c := 1 / lo) hlo
    (fun μ hμ => div_nonneg (by positivity) hμ.le) (fun μ hμ => by
      by_cases ha : a μ = 0
      · rw [ha]
        simp only [NNReal.coe_zero, zero_mul, zero_div]
        exact Set.indicator_nonneg (fun _ _ => (one_div_pos.2 hlo).le) _
      · obtain ⟨h1, h2⟩ := hsupp μ ha
        rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨h1, h2⟩)]
        have imaginary_part_inequality : (a μ : ℝ) ≤ 1 := by exact_mod_cast hle μ
        have ha0 : (0 : ℝ) ≤ a μ := (a μ).2
        calc (a μ : ℝ) * a μ / μ ≤ 1 / μ := by
              rw [div_le_div_iff_of_pos_right hμ]
              nlinarith
          _ ≤ 1 / lo := one_div_le_one_div_of_le hlo h1)
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) * a μ / μ ≤ 1 / lo * max (hi - lo) 0 := h
    _ ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hlo]
      exact max_le (by linarith) hlo.le

theorem integral_a_le_hi (a : ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hsupp : ∀ μ, a μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hle : ∀ μ, a μ ≤ 1) :
    ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) ≤ hi := by
  have h := integral_bound_on_interval (f := fun μ => (a μ : ℝ)) (lo := lo) (hi := hi) (c := 1) hlo
    (fun μ _ => (a μ).2) (fun μ _ => by
      by_cases ha : a μ = 0
      · rw [ha, NNReal.coe_zero]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hsupp μ ha)]
        exact_mod_cast hle μ)
  calc ∫ μ in Set.Ioi (0 : ℝ), (a μ : ℝ) ≤ 1 * max (hi - lo) 0 := h
    _ ≤ hi := by
      rw [one_mul]
      exact max_le (by linarith) hhi

variable {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem bounds_diophantine_approximation_bounds_10 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo)
    (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (h_weighted_sum_eq : hi ≤ 19 / 10 * lo) (hle : ∀ α j μ, st α j μ ≤ 1) :
    0 ≤ sum_st_diagonal n st ∧ sum_st_diagonal n st ≤ Fintype.card σ * n := by
  unfold sum_st_diagonal weighted_integral_sum_additive_combinatorics_sieve
  constructor
  · exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ =>
      setIntegral_nonneg measurableSet_Ioi fun μ hμ => div_nonneg (by positivity) (le_of_lt hμ)
  · calc ∑ α, ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α m μ : ℝ) * st α m μ / μ
        ≤ ∑ _α : σ, ∑ _m ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun m _ =>
            integral_a_sq_over_mu_le_one (st α m) hlo (hsupp α m) h_weighted_sum_eq (hle α m)
      _ = Fintype.card σ * n := by simp

theorem lower_bound_on_weighted_sum_diophantine_approximation_bounds_10 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hle : ∀ α j μ, st α j μ ≤ 1) :
    -(Fintype.card σ * n * hi) ≤ sum_st_difference_up_lo e n st := by
  unfold sum_st_difference_up_lo
  have hD0 : ∀ α, 0 ≤ sum_of_integrals n (st α) := fun α => Finset.sum_nonneg fun m _ =>
    setIntegral_nonneg measurableSet_Ioi fun μ _ => (st α m μ).2
  have hD1 : ∀ α, sum_of_integrals n (st α) ≤ n * hi := fun α => by
    unfold sum_of_integrals
    calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α m μ : ℝ)
        ≤ ∑ _m ∈ Finset.range n, hi :=
          Finset.sum_le_sum fun m _ => integral_a_le_hi (st α m) hlo hhi (hsupp α m) (hle α m)
      _ = n * hi := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (by omega : Fintype.card Pl ≤ Fintype.card σ)
  have aux_result : 0 ≤ (n : ℝ) * hi := mul_nonneg n.cast_nonneg hhi
  have hsum : ∑ h_perm : Pl, -((n : ℝ) * hi) = -(Fintype.card Pl * ((n : ℝ) * hi)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  calc -(Fintype.card σ * n * hi) ≤ ∑ h_perm : Pl, -((n : ℝ) * hi) := by
        rw [hsum]
        nlinarith [mul_le_mul_of_nonneg_right hcard aux_result]
    _ ≤ ∑ π, (sum_of_integrals n (st (e.up π)) - sum_of_integrals n (st (e.lo π))) :=
        Finset.sum_le_sum fun π _ => by linarith [hD0 (e.up π), hD1 (e.lo π)]

theorem nonneg_decomposition_of_sum (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    0 ≤ sum_up e n st ∧ 0 ≤ sum_lo_plus_inr e n st ∧ ∑ α, single_weight_integral_sum n (st α) = sum_up e n st + sum_lo_plus_inr e n st := by
  have hM : ∀ α, 0 ≤ single_weight_integral_sum n (st α) := fun α => Finset.sum_nonneg fun m _ =>
    setIntegral_nonneg measurableSet_Ioi fun μ hμ => div_nonneg (st α m μ).2 (le_of_lt hμ)
  refine ⟨Finset.sum_nonneg fun π _ => hM _,
    add_nonneg (Finset.sum_nonneg fun π _ => hM _) (Finset.sum_nonneg fun i _ => hM _), ?_⟩
  unfold sum_up sum_lo_plus_inr root_continuity_and_factorization.up root_continuity_and_factorization.lo
  rw [← e.sum_comp (fun α => single_weight_integral_sum n (st α)), Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  ring

theorem all_zero_when_state_vanishes (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) (h0 : ∀ α j μ, st α j μ = 0) :
    sum_st_diagonal n st = 0 ∧ sum_st_difference_up_lo e n st = 0 ∧ sum_up e n st = 0 ∧ sum_lo_plus_inr e n st = 0 := by
  simp [sum_st_diagonal, weighted_integral_sum_additive_combinatorics_sieve, sum_st_difference_up_lo, sum_of_integrals, sum_up, sum_lo_plus_inr, single_weight_integral_sum, h0]

end spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6

