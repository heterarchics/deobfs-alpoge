module
public import Proofs.eisenstein_power_series_2

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def half_im_upper_half_plane (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk ((τ.im / 2 : ℝ) * Complex.I) (by simpa using half_pos τ.im_pos)

private lemma qparam_norm_inequality_half_im {p : ℕ} (hp : 0 < p) (τ : ℍ) :
    ‖Function.Periodic.qParam p (τ : ℂ)‖ < ‖Function.Periodic.qParam p (half_im_upper_half_plane τ : ℂ)‖ := by
  have hτ := τ.im_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_lt_exp]
  simp only [half_im_upper_half_plane, UpperHalfPlane.coe_mk, mul_im, ofReal_re, Complex.I_im, ofReal_im,
    Complex.I_re, mul_one, mul_zero, add_zero, UpperHalfPlane.coe_im]
  rw [div_lt_div_iff_of_pos_right hp']
  nlinarith [Real.pi_pos]

private lemma qparam_series_summable_valuation_height_bounds_5_4 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hp : 0 < p) (hf : has_sum_qparam_condition p A f φ) (τ : ℍ) :
    Summable fun n => ‖PowerSeries.coeff n φ * Function.Periodic.qParam p (τ : ℂ) ^ n‖ := by
  set q := Function.Periodic.qParam p (τ : ℂ)
  set q' := Function.Periodic.qParam p (half_im_upper_half_plane τ : ℂ)
  have hlt : ‖q‖ < ‖q'‖ := qparam_norm_inequality_half_im hp τ
  have hq' : 0 < ‖q'‖ := (norm_nonneg q).trans_lt hlt
  obtain ⟨C, hC⟩ :=
    ((hf (half_im_upper_half_plane τ)).summable.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
  set ρ := ‖q‖ / ‖q'‖
  have h_delta_bound_4 : 0 ≤ ρ := div_nonneg (norm_nonneg _) hq'.le
  have rho_cont_diff : ρ < 1 := (div_lt_one hq').2 hlt
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one h_delta_bound_4 rho_cont_diff).mul_left C)
  have hn := hC ⟨n, rfl⟩
  have heq : ‖PowerSeries.coeff n φ * q ^ n‖ = ‖PowerSeries.coeff n φ * q' ^ n‖ * ρ ^ n := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow, mul_assoc, mul_div_cancel₀ _
      (pow_ne_zero _ hq'.ne')]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg h_delta_bound_4 _)

theorem has_sum_qparam_condition.qexpansion_smul {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (c : ℂ)
    (h : has_sum_qparam_condition p A f φ) : has_sum_qparam_condition p A (fun τ => c * f τ) (PowerSeries.C c * φ) := by
  intro τ
  convert (h τ).mul_left c using 1
  · funext n
    rw [PowerSeries.coeff_C_mul, mul_assoc]
  · ring

theorem has_sum_qparam_condition.add {p A : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hf : has_sum_qparam_condition p A f φ)
    (hg : has_sum_qparam_condition p A g ψ) : has_sum_qparam_condition p A (fun τ => f τ + g τ) (φ + ψ) := by
  intro τ
  convert (hf τ).add (hg τ) using 1
  · funext n
    rw [map_add, add_mul]
  · ring

theorem has_sum_qparam_condition.sub_2 {p A : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hf : has_sum_qparam_condition p A f φ)
    (hg : has_sum_qparam_condition p A g ψ) : has_sum_qparam_condition p A (fun τ => f τ - g τ) (φ - ψ) := by
  intro τ
  convert (hf τ).sub (hg τ) using 1
  · funext n
    rw [map_sub, sub_mul]
  · ring

theorem has_sum_qparam_condition.mul {p A B : ℕ} {f g : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hp : 0 < p)
    (hf : has_sum_qparam_condition p A f φ) (hg : has_sum_qparam_condition p B g ψ) :
    has_sum_qparam_condition p (A + B) (fun τ => f τ * g τ) (φ * ψ) := by
  intro τ
  set q := Function.Periodic.qParam p (τ : ℂ)
  have ha := qparam_series_summable_valuation_height_bounds_5_4 hp hf τ
  have hb := qparam_series_summable_valuation_height_bounds_5_4 hp hg τ
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb).of_norm
  have h_has_good_limit_11 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb
  rw [(hf τ).tsum_eq, (hg τ).tsum_eq] at h_has_good_limit_11
  convert hs.hasSum using 1
  · funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
    ring
  · rw [← h_has_good_limit_11, pow_add]
    ring

theorem has_sum_qparam_condition.qexpansion_shift_valuation_height_bounds_5 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hf : has_sum_qparam_condition p A f φ)
    (B : ℕ) : has_sum_qparam_condition p (A + B) f (PowerSeries.X ^ B * φ) := by
  intro τ
  set q := Function.Periodic.qParam p (τ : ℂ)
  refine (hasSum_nat_add_iff' B).mp ?_
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ i ∈ Finset.range B, PowerSeries.coeff i (PowerSeries.X ^ B * φ) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hBi : ¬ B ≤ i := by simpa using hi
      simp [PowerSeries.coeff_X_pow_mul', hBi]
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, sub_zero]
  convert (hf τ).mul_left (q ^ B) using 1
  · funext n
    simp only [PowerSeries.coeff_X_pow_mul', Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
      pow_add]
    ring
  · rw [pow_add]
    ring

theorem has_sum_qparam_condition.pow {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (hf : has_sum_qparam_condition p A f φ) (k : ℕ) : has_sum_qparam_condition p (k * A) (fun τ => f τ ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    intro τ
    simp only [pow_zero, zero_mul, mul_one, PowerSeries.coeff_one]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext n
    split_ifs <;> simp_all
  | succ k ih =>
    rw [Nat.succ_mul]
    simp only [pow_succ]
    exact ih.mul hp hf

end valuation_height_bounds_4
