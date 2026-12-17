import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.gamma_discriminant
import Proofs.gamma_log_expression

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

private lemma core_scaling_by_power (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q A : ℝ)
    (hF : Core.core_conditions F c m a b Q) (hA : 0 < A) (bounded_section_degree : 1 ≤ Q * A) :
    Core.core_conditions (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) c m a b (Q * A) := by
  obtain ⟨hdiff, ⟨C, hC⟩, house_zero_eq_zero_house_function_and_theta_polynomials, hQ, h_deg, nonvanishing_log_representation⟩ := hF
  have hE : ∀ s : ℂ, ((A : ℝ) : ℂ) ^ (s / 2) = Complex.exp ((Real.log A : ℂ) * (s / 2)) := by
    intro s
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hA.ne'), Complex.ofReal_log hA.le]
  have h_sum_elim_eq : (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) =
      (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) := by
    funext s; rw [hE]
  rw [h_sum_elim_eq]
  have disc_formula : ∀ x : ℂ, HasDerivAt (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2)))
      (Complex.exp ((Real.log A : ℂ) * (x / 2)) * ((Real.log A : ℂ) * (1 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => (Real.log A : ℂ) * (s / 2)) ((Real.log A : ℂ) * (1 / 2)) x :=
      ((hasDerivAt_id x).div_const 2).const_mul _
    exact h1.cexp
  have h_differentiable : Differentiable ℂ (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) :=
    fun x => (disc_formula x).differentiableAt
  have valuation_compat_2 : 0 ≤ C := by
    have h := hC 0
    have h2 : 0 ≤ C * Real.exp (C * ‖(0 : ℂ)‖ ^ (3 / 2 : ℝ)) := le_trans (norm_nonneg _) h
    exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)
  refine ⟨hdiff.mul h_differentiable, ?_, ?_, bounded_section_degree, h_deg, ?_⟩
  · set L := |Real.log A| with hessian_def
    have l_pos : 0 ≤ L := abs_nonneg _
    refine ⟨(C + L + 1) * Real.exp L, fun s => ?_⟩
    set t := ‖s‖ ^ (3 / 2 : ℝ) with t_def
    have height_of_finite_family_nonneg : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
    have hst : ‖s‖ ≤ 1 + t := by
      rcases le_or_gt ‖s‖ 1 with h | h
      · linarith
      · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
        rw [Real.rpow_one] at this
        linarith
    have h_sym : ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖ ≤ Real.exp L * Real.exp (L * t) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hasFDeriv_re_of_hasDerivAt : ((Real.log A : ℂ) * (s / 2)).re = Real.log A * (s.re / 2) := by
        simp [Complex.mul_re, Complex.div_re]
      rw [hasFDeriv_re_of_hasDerivAt]
      have h1 : Real.log A * (s.re / 2) ≤ L * ‖s‖ := by
        have h2 : |Real.log A * (s.re / 2)| ≤ L * ‖s‖ := by
          rw [abs_mul, hessian_def]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_div]
          have := Complex.abs_re_le_norm s
          have blocks_eq : |(2 : ℝ)| = 2 := by norm_num
          rw [blocks_eq]
          linarith [norm_nonneg s]
        exact le_trans (le_abs_self _) h2
      have h3 : L * ‖s‖ ≤ L * (1 + t) := mul_le_mul_of_nonneg_left hst l_pos
      nlinarith
    have hFn := hC s
    rw [norm_mul]
    have h_exp_eq_abs_norm : 1 ≤ Real.exp L := Real.one_le_exp l_pos
    have hK1 : C ≤ (C + L + 1) * Real.exp L := by nlinarith
    have hK2 : C + L ≤ (C + L + 1) * Real.exp L := by nlinarith
    calc ‖F s‖ * ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖
        ≤ (C * Real.exp (C * t)) * (Real.exp L * Real.exp (L * t)) :=
          mul_le_mul hFn h_sym (norm_nonneg _) (mul_nonneg valuation_compat_2 (Real.exp_pos _).le)
      _ = (C * Real.exp L) * Real.exp ((C + L) * t) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ ((C + L + 1) * Real.exp L) * Real.exp (((C + L + 1) * Real.exp L) * t) := by
          apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
          · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK2 height_of_finite_family_nonneg)
  · intro s hs
    apply house_zero_eq_zero_house_function_and_theta_polynomials s
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exact absurd h (Complex.exp_ne_zero _)
  · intro s hs
    have hFs : F s ≠ 0 := by
      intro h
      have := house_zero_eq_zero_house_function_and_theta_polynomials s h
      linarith
    have h_function_eq : (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) =
        F * (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) := rfl
    rw [h_function_eq, logDeriv_mul (f := F) (g := fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) s hFs
      (Complex.exp_ne_zero _) (hdiff s) (h_differentiable s), nonvanishing_log_representation s hs, logDeriv_apply, (disc_formula s).deriv]
    have h_log_height_nonneg_2 : Q ≠ 0 := by linarith
    unfold Core.core_log_gamma_expression
    rw [Real.log_mul h_log_height_nonneg_2 hA.ne']
    field_simp [Complex.exp_ne_zero]
    push_cast
    ring

theorem dirichlet_series_discriminant_ratio (hL : dedekind_zeta_rh) (hFE : dedekind_functional_equation) (hO : Hecke_L_growth_bound) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] :
    Core.core_conditions
      (fun s => spectrum_fiber_properties.dedekind_zeta_function hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
      (fun n => (spectrum_fiber_properties.ideal_power_sum_real K n : ℂ)) 1 (nrRealPlaces K + nrComplexPlaces K)
      (nrComplexPlaces K) |(discr L : ℝ)| := by
  have hK0 : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have l_pos : (discr L : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have abs_norm_pos_4 : 0 < |(discr K : ℝ)| := abs_pos.mpr hK0
  have h_pow_pos_6 : 0 < |(discr L : ℝ)| := abs_pos.mpr l_pos
  have bounded_section_degree : |(discr K : ℝ)| * (|(discr L : ℝ)| / |(discr K : ℝ)|) = |(discr L : ℝ)| := by
    field_simp
  have complexification_tensor_lift_2 : 1 ≤ |(discr L : ℝ)| := by
    have h : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h2 : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := by push_cast; rfl
    rw [← h2]; exact_mod_cast h
  have key := core_scaling_by_power _ _ _ _ _ _ _
    (spectrum_fiber_properties.core_discriminant_bound hL hFE hO K) (div_pos h_pow_pos_6 abs_norm_pos_4) (by rw [bounded_section_degree]; exact complexification_tensor_lift_2)
  rw [bounded_section_degree] at key
  exact key

end

end artin_l_function_frobenius
end invariant_function_structure
