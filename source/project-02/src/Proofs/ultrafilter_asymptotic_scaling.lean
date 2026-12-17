module

public import Proofs.separation_quotient_norm

@[expose] public section

open Filter Topology Asymptotics
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R) {f : ℕ → ℝ}

theorem lam_tendsto_at_top_asymptotic_bounds_and_scaling : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.lam_tendsto_at_top_asymptotic_bounds_and_scaling.mono_left R.hU)

theorem lam_ge_one_parameter_bounds_inequalities : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := (lam_tendsto_at_top_asymptotic_bounds_and_scaling S).eventually_ge_atTop 1

theorem j_at_least_one (R : ultrafilter_growth_data) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_ge_atTop 1

theorem eventually_pos_lambda_times_J : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [lam_ge_one_parameter_bounds_inequalities S, j_at_least_one R] with i h h'
  positivity

theorem f_is_small_o_lam (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  isLittleO_of_tendsto' ((lam_ge_one_parameter_bounds_inequalities S).mono fun _ h₁ h₀ => absurd (h₀ ▸ h₁) (by norm_num)) h

theorem bounded_seq_div_lambda_tendsto_zero {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := c).div_atTop (lam_tendsto_at_top_asymptotic_bounds_and_scaling S))
  filter_upwards [h] with i hi
  rw [norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

theorem const_is_O_j_pow_one_tenth (R : ultrafilter_growth_data) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound |c| ?_
  filter_upwards [j_at_least_one R] with i hi
  exact le_mul_of_one_le_right (abs_nonneg c) ((Real.one_le_rpow hi (by norm_num)).trans (le_abs_self _))

theorem lam_is_O_j_pow_one_tenth : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lam_bound_exp, j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num)).trans (le_abs_self _))

theorem nat_ceil_shift_is_O_j_pow_one_tenth (h₀ : ∀ i, 0 ≤ f i) (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (h.add (const_is_O_j_pow_one_tenth R (1 + c)))
  rw [Real.norm_natCast, Nat.cast_add]
  exact le_trans (by linarith [Nat.ceil_lt_add_one (h₀ i)]) (le_abs_self _)

theorem f_sq_is_small_o_lam_sq_times_J (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    (fun i => f i ^ 2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have power : (fun i => (R.J i ^ (1 / 10 : ℝ)) ^ 2) =o[(R.U : Filter ℕ)] R.J := by
    have base : (fun x : ℝ => x ^ (1 / 5 : ℝ)) =o[atTop] fun x => x ^ (1 : ℝ) := by
      refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun x hx h => absurd h (by positivity)) ?_
      refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
      norm_num
    refine (base.comp_tendsto (R.left_kernel_of_one_minus_eps.mono_left R.hU)).congr' ?_ (.of_forall fun i => Real.rpow_one _)
    filter_upwards [j_at_least_one R] with i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  refine ((h.pow 2).trans_isLittleO power).trans_isBigO (.of_bound' ?_)
  filter_upwards [lam_ge_one_parameter_bounds_inequalities S, j_at_least_one R] with i h₁ h₂
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ h₁)

theorem big_O_implies_eventually_bounded_ratio (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_pos_lambda_times_J S] with i hi pos
  rwa [abs_div, div_le_iff₀ (abs_pos.2 pos.ne')]

theorem inv_lam_mul_eq_div_lam (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]

end entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling
