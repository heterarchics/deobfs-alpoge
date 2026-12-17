module

public import Proofs.exponential_density_integral
public import Proofs.chebyshev_theta_deriv

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology Set

noncomputable def weighted_exponential_kernel (T v : ℝ) : ℝ :=
  cubic_relu_of_one_minus_exp T v * rexp (-v)

noncomputable def log_sum_with_hinge (S : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ S, Real.log p * max (v - Real.log p) 0

theorem integral_shift_Ioi (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), f u = ∫ v in Ioi a, f (v - a) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-a)) f (Ioi 0)
  have hs : (fun x => x + -a) ⁻¹' Ioi (0 : ℝ) = Ioi a := by
    ext x
    simp [← sub_eq_add_neg]
  rw [hs] at h
  rw [← h]
  simp [sub_eq_add_neg]

theorem ratio_as_integral_of_kernel {x p L : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hL : L ≤ Real.log x) :
    integrated_cutoff_function (x / p) / x =
      ∫ v in Ioi L, max (v - Real.log p) 0 * weighted_exponential_kernel (Real.log x) v := by
  have hxp : x / p = rexp (-(Real.log p - Real.log x)) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hp]
  rw [hxp, as_integral_additive_combinatorics_sieve,
    integral_shift_Ioi _ (Real.log x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi hL) (fun v boolean_component_weight => by
      have hv' : v ≤ Real.log x := not_lt.1 boolean_component_weight.2
      simp [weighted_exponential_kernel, cubic_relu_exp_eq_zero_when_v_le_T hv'])]
  rw [div_eq_iff hx.ne', ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  have h1 : cubic_relu_of_one_minus_exp 0 (v - Real.log x) = cubic_relu_of_one_minus_exp (Real.log x) v := by
    simp only [cubic_relu_of_one_minus_exp]
    ring_nf
  have h2 : rexp (-(v - Real.log x)) = rexp (-v) * x := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg]
    ring
  simp only [weighted_exponential_kernel]
  rw [h1, h2]
  ring_nf

theorem kernel_nonneg_and_bounded (T v : ℝ) : 0 ≤ weighted_exponential_kernel T v ∧ weighted_exponential_kernel T v ≤ 4 * rexp (-v) := by
  obtain ⟨h0, h4⟩ := cubic_relu_exp_bounded_by_four T v
  have he := Real.exp_pos (-v)
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h4 he.le⟩

theorem kernel_monotone_difference_bound {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ weighted_exponential_kernel t v - weighted_exponential_kernel t' v ∧
      weighted_exponential_kernel t v - weighted_exponential_kernel t' v ≤ 12 * rexp (t' - v) * rexp (-v) := by
  obtain ⟨h0, h1⟩ := cubic_relu_exp_monotone_difference_bound h v
  have he := Real.exp_pos (-v)
  simp only [weighted_exponential_kernel, ← sub_mul]
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h1 he.le⟩

theorem kernel_hinge_integrable (a T : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun v => max (v - a) 0 * weighted_exponential_kernel T v) (Ioi L) := by
  have hc := continuous_cubic_relu_exp T
  have hcont : Continuous fun v => max (v - a) 0 * weighted_exponential_kernel T v := by
    unfold weighted_exponential_kernel
    fun_prop
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi hL)
  refine (((integrable_t_times_exp_neg one_pos).const_mul 4).add
    ((exp_integrable_on_positive_reals one_pos).const_mul (4 * |a|))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := kernel_nonneg_and_bounded T u
  have hu' : (0 : ℝ) < u := hu
  have hm : max (u - a) 0 ≤ u + |a| := max_le (by linarith [neg_abs_le a])
    (by linarith [abs_nonneg a])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) h0)]
  simp only [Pi.add_apply, one_mul]
  calc max (u - a) 0 * weighted_exponential_kernel T u ≤ (u + |a|) * (4 * rexp (-u)) :=
        mul_le_mul hm h4 h0 (by linarith [abs_nonneg a])
    _ = 4 * (u * rexp (-u)) + 4 * |a| * rexp (-u) := by ring

theorem sum_log_ratio_equals_integral_difference {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) {x x' : ℝ}
    (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∑ p ∈ S, Real.log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') =
      ∫ v in Ioi (Real.log x),
        (weighted_exponential_kernel (Real.log x) v - weighted_exponential_kernel (Real.log x') v) * log_sum_with_hinge S v := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_reg_cond : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have log_height_bound_2 : ∀ p ∈ S, Real.log p *
      (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') =
      ∫ v in Ioi (Real.log x), Real.log p * (max (v - Real.log p) 0 * weighted_exponential_kernel (Real.log x) v -
        max (v - Real.log p) 0 * weighted_exponential_kernel (Real.log x') v) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
    rw [ratio_as_integral_of_kernel hx0 hp0 le_rfl,
      ratio_as_integral_of_kernel (hx0.trans_le hxx) hp0 h_reg_cond, ← integral_sub
        (kernel_hinge_integrable _ _ hL) (kernel_hinge_integrable _ _ hL),
      ← integral_const_mul]
  rw [Finset.sum_congr rfl log_height_bound_2, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [log_sum_with_hinge, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · intro p _
    exact ((kernel_hinge_integrable _ _ hL).sub
      (kernel_hinge_integrable _ _ hL)).const_mul _

theorem log_ratio_nonneg_subtraction {x x' p : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    (hp : 0 < p) :
    0 ≤ integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x' := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_reg_cond : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  rw [ratio_as_integral_of_kernel hx0 hp le_rfl,
    ratio_as_integral_of_kernel (hx0.trans_le hxx) hp h_reg_cond, ← integral_sub
      (kernel_hinge_integrable _ _ hL) (kernel_hinge_integrable _ _ hL)]
  refine setIntegral_nonneg measurableSet_Ioi fun v _ => ?_
  rw [← mul_sub]
  exact mul_nonneg (le_max_right _ _) (kernel_monotone_difference_bound h_reg_cond v).1

end additive_combinatorics_sieve
