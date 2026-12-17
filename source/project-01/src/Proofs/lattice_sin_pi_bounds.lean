import Mathlib
import Proofs.weierstrass_function_bounds
import Proofs.period_pair_lattice_bounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A Complex

lemma norm_sin_le_exp_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.sin w‖ = ‖(cexp (-w * I) - cexp (w * I)) * I‖ := by rw [Complex.two_sin]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_sub_le (cexp (-w * I)) (cexp (w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma norm_cos_le_exp_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.cos w‖ = ‖cexp (w * I) + cexp (-w * I)‖ := by rw [Complex.two_cos]
  rw [norm_mul] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_add_le (cexp (w * I)) (cexp (-w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma normSq_sin_add_mul_I (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * I)) = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith [h1, h2]

lemma sin_pi_mul_lower_bound_half (w : ℂ) (hw : |w.re| ≤ 1 / 2) :
    2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have h_submodule_pow_le : (Real.pi : ℂ) * w = ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq := normSq_sin_add_mul_I (Real.pi * w.re) (Real.pi * w.im)
  rw [← h_submodule_pow_le] at hsq
  have hpi := Real.pi_pos
  have h_pi_gt_three : 3 < Real.pi := Real.pi_gt_three
  have hs : 2 * |w.re| ≤ |Real.sin (Real.pi * w.re)| := by
    have h0 : 0 ≤ Real.pi * |w.re| := by positivity
    have h1 : Real.pi * |w.re| ≤ Real.pi / 2 := by nlinarith [abs_nonneg w.re]
    have := Real.mul_le_sin h0 h1
    have e : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |w.re|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
      rcases abs_cases w.re with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hnn ⊢; exact abs_of_nonneg hnn
      · have hx : w.re = -|w.re| := by linarith
        conv_lhs => rw [hx]
        rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    rw [e]
    calc 2 * |w.re| = 2 / Real.pi * (Real.pi * |w.re|) := by field_simp
      _ ≤ _ := this
  have h_approx_cond_2 : 2 * |w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
    have : |Real.pi * w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
      rcases le_total 0 (Real.pi * w.im) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        exact Real.self_le_sinh_iff.mpr h
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
        rw [Real.sinh_neg] at this
        linarith
    rw [abs_mul, abs_of_pos hpi] at this
    nlinarith [abs_nonneg w.im]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [Complex.sq_norm, hsq]
  have field_extension_valuation_closure : (2 * |w.re|) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hs 2
  have existence_of_t_and_pi : (2 * |w.im|) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) h_approx_cond_2 2
  have : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 := by
    rw [hn2, mul_pow, hn]
    have := sq_abs w.re; have := sq_abs w.im
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this

lemma sin_pi_mul_lower_bound_delta (w : ℂ) (δ : ℝ) (h : ∀ n : ℤ, δ ≤ ‖w - n‖) :
    2 * δ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set m := round w.re
  have hr : |(w - m).re| ≤ 1 / 2 := by simpa using abs_sub_round w.re
  have h1 := sin_pi_mul_lower_bound_half (w - m) hr
  have e : Complex.sin ((Real.pi : ℂ) * (w - m)) =
      Complex.sin ((Real.pi : ℂ) * w) * Complex.cos ((m : ℂ) * Real.pi) := by
    rw [mul_sub, Complex.sin_sub, mul_comm (Real.pi : ℂ) (m : ℂ), Complex.sin_int_mul_pi]; ring
  have hc : ‖Complex.cos ((m : ℂ) * Real.pi)‖ = 1 := by
    have := Complex.sin_sq_add_cos_sq ((m : ℂ) * Real.pi)
    rw [Complex.sin_int_mul_pi] at this
    have h2 : Complex.cos ((m : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
    have := congrArg norm h2
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  rw [e, norm_mul, hc, mul_one] at h1
  linarith [h m]

lemma sin_pi_mul_upper_bound (u : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) :
    ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.pi * Real.exp (Real.pi * R) * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) (s := Metric.closedBall (0 : ℂ) R)
    (x := 0) (y := u) (C := Real.pi * Real.exp (Real.pi * R))
    (fun x _ => by fun_prop)
    (fun x hx => by
      have hd : deriv (fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) x =
          Complex.cos ((Real.pi : ℂ) * x) * Real.pi := by
        have := ((hasDerivAt_id x).const_mul (Real.pi : ℂ)).csin
        simp only [id, mul_one] at this
        exact this.deriv
      rw [hd, norm_mul]
      have hx' : ‖x‖ ≤ R := by simpa using hx
      have h1 := norm_cos_le_exp_im ((Real.pi : ℂ) * x)
      have h2 : |((Real.pi : ℂ) * x).im| ≤ Real.pi * R := by
        have : ((Real.pi : ℂ) * x).im = Real.pi * x.im := by simp
        rw [this, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm x).trans hx') Real.pi_pos.le
      have h3 := h1.trans (Real.exp_le_exp.mpr h2)
      have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      nlinarith [Real.pi_pos, norm_nonneg (Complex.cos ((Real.pi : ℂ) * x))])
    (convex_closedBall 0 R) (by simp [hR]) (by simpa using hu)
  simpa using key

section shifted_submodule_shift

variable (L : PeriodPair)

lemma lattice_periods_nonzero (hL : hermite_reduction_conditions L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

lemma lattice_tau_im_ge_half (hL : hermite_reduction_conditions L) : 1 / 2 ≤ (L.ω₂ / L.ω₁).im := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have : τ.re * τ.re ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith

lemma integer_quadratic_form_ge_one (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by
  have key : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
      subst ha; simp; exact Int.one_le_abs hb |>.trans (by nlinarith [abs_nonneg b, sq_abs b])
    rcases eq_or_ne b 0 with hb | hb
    · subst hb; simp; nlinarith [Int.one_le_abs ha, sq_abs a, abs_nonneg a]
    have h1 := Int.one_le_abs ha
    have h2 := Int.one_le_abs hb
    rw [abs_mul, ← sq_abs a, ← sq_abs b]
    nlinarith
  exact_mod_cast key

lemma lattice_point_norm_ge_one (hL : hermite_reduction_conditions L) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ ‖(a : ℂ) + b * (L.ω₂ / L.ω₁)‖ := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have hr : |2 * (a * b * τ.re)| ≤ |(a : ℝ) * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg ((a : ℝ) * b)]
  have hq : ‖(a : ℂ) + b * τ‖ ^ 2 = (a + b * τ.re) ^ 2 + (b * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi := integer_quadratic_form_ge_one a b h
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (τ.re * τ.re + τ.im * τ.im) := by nlinarith [sq_nonneg (b : ℝ)]
  have : 1 ≤ ‖(a : ℂ) + b * τ‖ ^ 2 := by
    rw [hq]; nlinarith [neg_abs_le (2 * (a * b * τ.re))]
  nlinarith [norm_nonneg ((a : ℂ) + b * τ)]

def good_basis_data (ℓ : ℝ) (σ : ℂ) : Prop :=
  1 / (2 * ℓ) ≤ |σ.im| ∧ ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 / ℓ ≤ ‖(a : ℂ) + b * σ‖

lemma lattice_tau_satisfies_reduction (hL : hermite_reduction_conditions L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : good_basis_data ℓ (L.ω₂ / L.ω₁) := by
  have hi := lattice_tau_im_ge_half L hL
  refine ⟨?_, fun a b h => ?_⟩
  · rw [abs_of_pos (by linarith)]
    calc 1 / (2 * ℓ) ≤ 1 / 2 := by gcongr; linarith
      _ ≤ _ := hi
  · calc 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; exact hℓ
      _ ≤ _ := lattice_point_norm_ge_one L hL a b h

lemma lattice_inv_tau_satisfies_reduction (hL : hermite_reduction_conditions L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hτ : ‖L.ω₂ / L.ω₁‖ ≤ ℓ) :
    good_basis_data ℓ (L.ω₁ / L.ω₂) := by
  obtain ⟨n1, real_combined_power_bound⟩ := lattice_periods_nonzero L hL
  have hi := lattice_tau_im_ge_half L hL
  set τ := L.ω₂ / L.ω₁ with tau_def_proof
  have g_nonzero_tau : τ ≠ 0 := div_ne_zero real_combined_power_bound n1
  have hinv : L.ω₁ / L.ω₂ = τ⁻¹ := by rw [tau_def_proof, inv_div]
  rw [hinv]
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr g_nonzero_tau
  have hasFDeriv_re_of_hasDerivAt : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.mp hL.2.1; nlinarith
  have hasFDeriv_im_of_hasDerivAt : τ.im ≤ ℓ := (Complex.im_le_norm τ).trans hτ
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hns,
      le_div_iff₀ hns, Complex.normSq_apply]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  · have e : (a : ℂ) + b * τ⁻¹ = ((b : ℂ) + a * τ) / τ := by field_simp; ring
    rw [e, norm_div]
    have hm := lattice_point_norm_ge_one L hL b a h.symm
    have tau_norm_pos : 0 < ‖τ‖ := norm_pos_iff.mpr g_nonzero_tau
    rw [div_le_div_iff₀ (by linarith) tau_norm_pos]
    nlinarith

lemma lattice_mem_iff_omega1 (h1 : L.ω₁ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₁ * (a + b * (L.ω₂ / L.ω₁)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩

lemma lattice_mem_iff_omega2 (h2 : L.ω₂ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₂ * (a + b * (L.ω₁ / L.ω₂)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩

end shifted_submodule_shift

section Blocks

variable {l : ℂ} (Λ : lattice_relation_data l)

lemma fin4_lattice_properties (i : Fin 4) :
    Λ.half_periods i ≠ 0 ∧
    (∀ z, z ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice ↔ ∃ a b : ℤ, z = Λ.half_periods i * (a + b * period_ratio_vector Λ i)) ∧
    ‖(Λ.main_existence_theorem_homogeneous_approximation_4 i).ω₁‖ ≤ ‖Λ.half_periods i‖ ∧ hermite_reduction_conditions (Λ.main_existence_theorem_homogeneous_approximation_4 i) := by
  have r1 := Λ.nondegenerate_kernel_trivial
  have r2 := Λ.transition_matrix_injective
  obtain ⟨a1, a2⟩ := lattice_periods_nonzero _ r1
  obtain ⟨box_power, box_scalar_multiple⟩ := lattice_periods_nonzero _ r2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := r1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have rho_inv_mul_eq_one : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := r2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr box_power), one_mul] at this; exact this
  fin_cases i <;> simp only [lattice_relation_data.half_periods, lattice_relation_data.main_existence_theorem_homogeneous_approximation_4, period_ratio_vector] <;> norm_num
  · exact ⟨a1, lattice_mem_iff_omega1 _ a1, r1⟩
  · exact ⟨a2, lattice_mem_iff_omega2 _ a2, m1, r1⟩
  · exact ⟨box_power, lattice_mem_iff_omega1 _ box_power, r2⟩
  · exact ⟨box_scalar_multiple, lattice_mem_iff_omega2 _ box_scalar_multiple, rho_inv_mul_eq_one, r2⟩

lemma ratio_bound_implies_condition (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (h1 : ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ)
    (h2 : ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ) (i : Fin 4) : good_basis_data ℓ (period_ratio_vector Λ i) := by
  fin_cases i <;> simp only [period_ratio_vector] <;> norm_num
  · exact lattice_tau_satisfies_reduction _ Λ.nondegenerate_kernel_trivial ℓ hℓ
  · exact lattice_inv_tau_satisfies_reduction _ Λ.nondegenerate_kernel_trivial ℓ hℓ h1
  · exact lattice_tau_satisfies_reduction _ Λ.transition_matrix_injective ℓ hℓ
  · exact lattice_inv_tau_satisfies_reduction _ Λ.transition_matrix_injective ℓ hℓ h2

lemma imag_nonzero (i : Fin 4) : (period_ratio_vector Λ i).im ≠ 0 := by
  have := ratio_bound_implies_condition Λ (max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) i
  have h := this.1
  intro h0
  rw [h0, abs_zero] at h
  have : 0 < 1 / (2 * max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) := by positivity
  linarith

end Blocks

section Factors

variable {l : ℂ} (Λ : lattice_relation_data l)

lemma finset_Icc_card_lattice_trigonometric_bounds (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

lemma integer_times_imaginary_bounded (ℓ : ℕ) (i : Fin 4) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i)) :
    |(k : ℝ) * (period_ratio_vector Λ i).im| ≤ A.x0_2 ℓ + 2 := by
  have hI : 0 < |(period_ratio_vector Λ i).im| := abs_pos.mpr (imag_nonzero Λ i)
  have hY : 0 ≤ A.x0_2 ℓ + 2 := by unfold A.x0_2; positivity
  have hK : ((A.power_bound_property Λ ℓ i : ℕ) : ℝ) ≤ (A.x0_2 ℓ + 2) / |(period_ratio_vector Λ i).im| := Nat.floor_le (by positivity)
  have hk' : |(k : ℝ)| ≤ (A.power_bound_property Λ ℓ i : ℝ) := by
    rw [Finset.mem_Icc] at hk
    rw [abs_le]; constructor <;> [have := hk.1; have := hk.2] <;> exact_mod_cast (by omega)
  rw [abs_mul]
  calc |(k : ℝ)| * |(period_ratio_vector Λ i).im| ≤ (A.x0_2 ℓ + 2) / |(period_ratio_vector Λ i).im| * |(period_ratio_vector Λ i).im| := by
        gcongr; exact hk'.trans hK
    _ = A.x0_2 ℓ + 2 := by field_simp

lemma imaginary_bound_implies_interval (ℓ : ℕ) (i : Fin 4) (b : ℤ) (h : |(b : ℝ) * (period_ratio_vector Λ i).im| < A.x0_2 ℓ + 2) :
    b ∈ Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i) := by
  have hI : 0 < |(period_ratio_vector Λ i).im| := abs_pos.mpr (imag_nonzero Λ i)
  rw [abs_mul, ← lt_div_iff₀ hI] at h
  have h1 : b.natAbs ≤ A.power_bound_property Λ ℓ i := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le
  rw [Finset.mem_Icc]; constructor <;> omega

lemma count_scaled (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (i : Fin 4) (hg : good_basis_data ℓ (period_ratio_vector Λ i)) :
    (2 * A.power_bound_property Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * A.x0_2 ℓ := by
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hI : 0 < |(period_ratio_vector Λ i).im| := abs_pos.mpr (imag_nonzero Λ i)
  have hY : 0 ≤ A.x0_2 ℓ + 2 := by unfold A.x0_2; positivity
  have hK : ((A.power_bound_property Λ ℓ i : ℕ) : ℝ) ≤ (A.x0_2 ℓ + 2) / |(period_ratio_vector Λ i).im| := Nat.floor_le (by positivity)
  have h2 : (A.x0_2 ℓ + 2) / |(period_ratio_vector Λ i).im| ≤ (A.x0_2 ℓ + 2) * (2 * ℓ) := by
    rw [div_le_iff₀ hI]
    have := hg.1
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have x0_lower : 9 ≤ A.x0_2 ℓ := by
    unfold A.x0_2; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  nlinarith

lemma periodicity_sign_shift (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    finite_sin_product Λ ℓ i (ζ + 1) = (-1) ^ (Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i)).card * finite_sin_product Λ ℓ i ζ := by
  unfold finite_sin_product
  rw [← Finset.prod_neg]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (Real.pi : ℂ) * (ζ + 1 - k * period_ratio_vector Λ i) = (Real.pi : ℂ) * (ζ - k * period_ratio_vector Λ i) + Real.pi by ring,
    Complex.sin_add_pi]

lemma square_periodicity (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    finite_sin_product Λ ℓ i (ζ + 1) ^ 2 = finite_sin_product Λ ℓ i ζ ^ 2 := by
  rw [periodicity_sign_shift, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

lemma half_period_in_lattice_not_half (i : Fin 4) : Λ.half_periods i ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice :=
  ((fin4_lattice_properties Λ i).2.1 _).mpr ⟨1, 0, by simp⟩

lemma unit_periodicity (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : pushforward_3 Λ ℓ i (ζ + 1) = pushforward_3 Λ ℓ i ζ := by
  have ratio_le_sum_cross := half_period_in_lattice_not_half Λ i
  have e : Λ.half_periods i * (ζ + 1) = Λ.half_periods i * ζ + Λ.half_periods i := by ring
  have hiff : Λ.half_periods i * (ζ + 1) ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice ↔ Λ.half_periods i * ζ ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := by
    rw [e]; exact ⟨fun h => by simpa using Submodule.sub_mem _ h ratio_le_sum_cross, fun h => Submodule.add_mem _ h ratio_le_sum_cross⟩
  unfold pushforward_3
  by_cases h : Λ.half_periods i * ζ ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hf : (fun z => finite_sin_product Λ ℓ i (z + 1)) =
        fun z => (-1 : ℂ) ^ (Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i)).card * finite_sin_product Λ ℓ i z :=
      funext fun z => periodicity_sign_shift Λ ℓ i z
    have hd := congrArg (fun g => deriv g ζ) hf
    simp only [deriv_comp_add_const, deriv_const_mul_field'] at hd
    rw [hd, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, square_periodicity]
    unfold lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice
    rw [e, PeriodPair.weierstrassP_add_coe (Λ.main_existence_theorem_homogeneous_approximation_4 i) (Λ.half_periods i * ζ) ⟨_, ratio_le_sum_cross⟩]

end Factors

end elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.A elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

theorem main_result_weierstrass_period_bounds : elliptic_torsion_conjecture.weierstrass_period_bounds.A.prop_periodicity := fun l Λ ℓ i ζ =>
  ⟨square_periodicity Λ ℓ i ζ, unit_periodicity Λ ℓ i ζ⟩

theorem lattice_trigonometric_bounds.conditional_result_1_weierstrass_period_bounds (h2f : elliptic_torsion_conjecture.weierstrass_period_bounds.A.period_ratio_bound_weierstrass_function_properties) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.lattice_imaginary_part_and_width_bound := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h_lower_bound_l
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := ratio_bound_implies_condition Λ ℓ (by linarith) t1 t2 i
  exact ⟨hg.1, count_scaled Λ ℓ H.h_lower_bound_l i hg⟩

theorem lattice_trigonometric_bounds.conditional_result_2 (h2f : elliptic_torsion_conjecture.weierstrass_period_bounds.A.period_ratio_bound_weierstrass_function_properties) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.prop_lower_bound := by
  intro l Λ ℓ K1 _ _ ι l1 r H i ζ hζ
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h_lower_bound_l
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := ratio_bound_implies_condition Λ ℓ (by linarith) t1 t2 i
  have hc := count_scaled Λ ℓ H.h_lower_bound_l i hg
  have h_last_bound_2 : (0 : ℝ) < ℓ := by linarith
  have hf : ∀ k ∈ Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i),
      1 / (4 * (ℓ : ℝ)) ≤ ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * period_ratio_vector Λ i))‖ := by
    intro k _
    have h2 := sin_pi_mul_lower_bound_delta (ζ - k * period_ratio_vector Λ i) (1 / (4 * ℓ)) (fun n => by
      have hm := hg.2 (1 - 2 * n) (-2 * k) (Or.inl (by omega))
      have e : ((1 - 2 * n : ℤ) : ℂ) + ((-2 * k : ℤ) : ℂ) * period_ratio_vector Λ i =
          2 * (1 / 2 - (n + k * period_ratio_vector Λ i)) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_two] at hm
      have t := norm_sub_le (ζ - k * period_ratio_vector Λ i - n) (ζ - 1 / 2)
      have e2 : (ζ - k * period_ratio_vector Λ i - n) - (ζ - 1 / 2) = 1 / 2 - ((n : ℂ) + k * period_ratio_vector Λ i) := by ring
      rw [e2] at t
      have : 1 / (4 * (ℓ : ℝ)) = 1 / (2 * ℓ) - 1 / (4 * ℓ) := by field_simp; norm_num
      have : 1 / (2 * (ℓ : ℝ)) = 1 / ℓ / 2 := by field_simp
      linarith)
    have : 1 / (4 * (ℓ : ℝ)) ≤ 2 * (1 / (4 * ℓ)) := by
      have : 0 ≤ 1 / (4 * (ℓ : ℝ)) := by positivity
      linarith
    linarith
  unfold finite_sin_product
  rw [norm_prod]
  have hp : (1 / (4 * (ℓ : ℝ))) ^ (Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i)).card ≤
      ∏ k ∈ Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i),
        ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * period_ratio_vector Λ i))‖ := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hf
  rw [finset_Icc_card_lattice_trigonometric_bounds] at hp
  refine le_trans ?_ hp
  rw [Real.rpow_neg (by positivity), one_div, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact_mod_cast hc

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A

lemma aeval_expansion_lattice_trigonometric_bounds {l : ℂ} (Λ : lattice_relation_data l) (z : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (Λ.teichmuller_product z) (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F)) =
      ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) * ∏ i, Λ.shifted_weierstrass_p_weierstrass_height_lattice i (z i) ^ (m i) := by
  rw [rename_low_vars, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1

end elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.A elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

theorem secondary_main_result_weierstrass_period_bounds : elliptic_torsion_conjecture.weierstrass_period_bounds.A.prop_factorization := by
  intro l Λ ℓ F t s total_coeff_degree degree_bound_eq_3
  rw [aeval_expansion_lattice_trigonometric_bounds, Finset.mul_sum, multivariate_construction]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : m i ≤ elliptic_torsion_conjecture.weierstrass_period_bounds.power_fourteen ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (total_coeff_degree i).le
  rw [pushforward_3, if_neg (degree_bound_eq_3 i), mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A Filter Topology

section coefficients_analytic_on

variable {l : ℂ} (Λ : lattice_relation_data l) (ℓ : ℕ) (i : Fin 4)

lemma function_differentiable : Differentiable ℂ (finite_sin_product Λ ℓ i) := by
  unfold finite_sin_product; fun_prop

lemma kernel_vanishes_on_lattice (obtain_laurent : ℂ) (h : Λ.half_periods i * obtain_laurent ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) (hI : |obtain_laurent.im| < A.x0_2 ℓ + 2) :
    finite_sin_product Λ ℓ i obtain_laurent = 0 := by
  obtain ⟨a, b, hab⟩ := ((fin4_lattice_properties Λ i).2.1 _).mp h
  have hz : obtain_laurent = a + b * period_ratio_vector Λ i := mul_left_cancel₀ (fin4_lattice_properties Λ i).1 hab
  have hb := imaginary_bound_implies_interval Λ ℓ i b (by rw [hz] at hI; simpa using hI)
  unfold finite_sin_product
  apply Finset.prod_eq_zero hb
  rw [hz, show (Real.pi : ℂ) * (a + b * period_ratio_vector Λ i - b * period_ratio_vector Λ i) = a * Real.pi by ring]
  exact Complex.sin_int_mul_pi a

lemma lattice_point_isolated (obtain_laurent : ℂ) : ∀ᶠ ζ in 𝓝 obtain_laurent,
    Λ.half_periods i * ζ ∉ ((Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice : Set ℂ) \ {Λ.half_periods i * obtain_laurent} :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((Λ.main_existence_theorem_homogeneous_approximation_4 i).compl_lattice_sdiff_singleton_mem_nhds (Λ.half_periods i * obtain_laurent))

lemma quotient_function_differentiable (obtain_laurent : ℂ) (hI : |obtain_laurent.im| < A.x0_2 ℓ + 2) : DifferentiableAt ℂ (pushforward_3 Λ ℓ i) obtain_laurent := by
  have hϖ := (fin4_lattice_properties Λ i).1
  by_cases h : Λ.half_periods i * obtain_laurent ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice
  · have hS0 := kernel_vanishes_on_lattice Λ ℓ i obtain_laurent h hI
    have heq : pushforward_3 Λ ℓ i =ᶠ[𝓝 obtain_laurent] fun ζ => (dslope (finite_sin_product Λ ℓ i) obtain_laurent ζ) ^ 2 / Λ.half_periods i ^ 2 *
        ((Λ.half_periods i * ζ - Λ.half_periods i * obtain_laurent) ^ 2 *
          PeriodPair.weierstrassPExcept (Λ.main_existence_theorem_homogeneous_approximation_4 i) (Λ.half_periods i * obtain_laurent) (Λ.half_periods i * ζ) + 1 -
          (Λ.half_periods i * ζ - Λ.half_periods i * obtain_laurent) ^ 2 / (Λ.half_periods i * obtain_laurent) ^ 2) -
        finite_sin_product Λ ℓ i ζ ^ 2 * (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l / 3) := by
      filter_upwards [lattice_point_isolated Λ i obtain_laurent] with ζ hζ
      by_cases hz : ζ = obtain_laurent
      · subst hz
        rw [pushforward_3, if_pos h, dslope_same, hS0]
        simp
      · have kernel_nonzero : Λ.half_periods i * ζ ≠ Λ.half_periods i * obtain_laurent := fun he => hz (mul_left_cancel₀ hϖ he)
        have hn : Λ.half_periods i * ζ ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := fun hm => hζ ⟨hm, kernel_nonzero⟩
        rw [pushforward_3, if_neg hn]
        have h_weierstrass_eval := (Λ.main_existence_theorem_homogeneous_approximation_4 i).ite_eq_one_sub_sq_mul_weierstrassP (Λ.half_periods i * obtain_laurent) h (Λ.half_periods i * ζ)
        rw [if_neg kernel_nonzero] at h_weierstrass_eval
        have theorem_aux := sub_smul_dslope (finite_sin_product Λ ℓ i) obtain_laurent ζ
        rw [hS0, sub_zero, smul_eq_mul] at theorem_aux
        simp only [lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice]
        rw [← h_weierstrass_eval, ← theorem_aux]
        field_simp
    rw [heq.differentiableAt_iff]
    have h_sum_in_span : DifferentiableAt ℂ (dslope (finite_sin_product Λ ℓ i) obtain_laurent) obtain_laurent :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (function_differentiable Λ ℓ i).differentiableOn).differentiableAt Filter.univ_mem
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept (Λ.main_existence_theorem_homogeneous_approximation_4 i) (Λ.half_periods i * obtain_laurent))
        (Λ.half_periods i * obtain_laurent) := ((Λ.main_existence_theorem_homogeneous_approximation_4 i).analyticAt_weierstrassPExcept _).differentiableAt
    have h_linear_map : DifferentiableAt ℂ (fun ζ : ℂ => Λ.half_periods i * ζ) obtain_laurent := differentiableAt_id.const_mul _
    have hP' : DifferentiableAt ℂ (fun ζ : ℂ =>
        PeriodPair.weierstrassPExcept (Λ.main_existence_theorem_homogeneous_approximation_4 i) (Λ.half_periods i * obtain_laurent) (Λ.half_periods i * ζ)) obtain_laurent :=
      hP.comp obtain_laurent h_linear_map
    have hq : DifferentiableAt ℂ (fun ζ : ℂ => (Λ.half_periods i * ζ - Λ.half_periods i * obtain_laurent) ^ 2) obtain_laurent :=
      (h_linear_map.sub_const _).pow 2
    exact (((h_sum_in_span.pow 2).div_const _).mul (((hq.mul hP').add_const 1).sub (hq.div_const _))).sub
      (((function_differentiable Λ ℓ i obtain_laurent).pow 2).mul_const _)
  · have hopen : ∀ᶠ ζ in 𝓝 obtain_laurent, Λ.half_periods i * ζ ∉ ((Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        ((Λ.main_existence_theorem_homogeneous_approximation_4 i).isClosed_lattice.isOpen_compl.mem_nhds h)
    have heq : pushforward_3 Λ ℓ i =ᶠ[𝓝 obtain_laurent] fun ζ => finite_sin_product Λ ℓ i ζ ^ 2 * Λ.shifted_weierstrass_p_weierstrass_height_lattice i (Λ.half_periods i * ζ) := by
      filter_upwards [hopen] with ζ hζ
      unfold pushforward_3; exact if_neg (fun hm => hζ hm)
    rw [heq.differentiableAt_iff]
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i)) (Λ.half_periods i * obtain_laurent) :=
      (Λ.main_existence_theorem_homogeneous_approximation_4 i).differentiableOn_weierstrassP.differentiableAt
        ((Λ.main_existence_theorem_homogeneous_approximation_4 i).isClosed_lattice.isOpen_compl.mem_nhds h)
    simp only [lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice]
    exact ((function_differentiable Λ ℓ i obtain_laurent).pow 2).mul
      ((hP.comp obtain_laurent (differentiableAt_id.const_mul _)).sub_const _)

end coefficients_analytic_on

lemma norm_bound_lattice_trigonometric_bounds {l : ℂ} (Λ : lattice_relation_data l) : ‖elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l‖ ≤ 3 + 1260 * ‖Λ.L1.ω₁‖⁻¹ ^ 4 := by
  have hc : (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) ^ 2 / 3 - Λ.L1.g₂ / 4 = l := by
    have h := congrArg (fun p => p.coeff 1) Λ.def_legendre_transform
    have hf : elliptic_torsion_conjecture.f l = Polynomial.X ^ 3 - Polynomial.C (1 + l) * Polynomial.X ^ 2 +
        Polynomial.C l * Polynomial.X := by
      simp only [elliptic_torsion_conjecture.f, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hf] at h
    simp only [shifted_weierstrass_polynomial] at h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, pow_succ, mul_add, add_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul] at h
    linear_combination h
  set W := ‖Λ.L1.ω₁‖⁻¹ with hW
  have h_w_nonneg : 0 ≤ W := by positivity
  obtain ⟨hsum, hle⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.pigeonhole_log_shift_existence_holds Λ.L1 Λ.nondegenerate_kernel_trivial
  have exists_orthogonal_nilpotent_element := (elliptic_torsion_conjecture.weierstrass_period_bounds.exponential_sum_gap_holds Λ.L1 Λ.nondegenerate_kernel_trivial).2
  have existence_special_eigenvector : ∀ w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ ≤ W * ‖(w : ℂ)‖⁻¹ ^ 3 := by
    intro w
    rw [norm_inv, norm_pow, ← inv_pow]
    by_cases hw : (w : ℂ) = 0
    · simp [hw]
    · have h1 : ‖(w : ℂ)‖⁻¹ ≤ W := by
        rw [hW]; exact inv_anti₀ (norm_pos_iff.mpr (lattice_periods_nonzero _ Λ.nondegenerate_kernel_trivial).1) (exists_orthogonal_nilpotent_element w w.2 hw)
      rw [pow_succ]
      nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg (w : ℂ))) 3]
  have pfaffian_as_determinant_of_submatrix : Summable fun w : Λ.L1.lattice => W * ‖(w : ℂ)‖⁻¹ ^ 3 := hsum.mul_left W
  have hs1 : Summable fun w : Λ.L1.lattice => ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) existence_special_eigenvector pfaffian_as_determinant_of_submatrix
  have hG : ‖Λ.L1.G 4‖ ≤ 21 * W ^ 4 := by
    calc ‖Λ.L1.G 4‖ ≤ ∑' w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' w : Λ.L1.lattice, W * ‖(w : ℂ)‖⁻¹ ^ 3 := Summable.tsum_le_tsum existence_special_eigenvector hs1 pfaffian_as_determinant_of_submatrix
      _ = W * ∑' w : Λ.L1.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := tsum_mul_left
      _ ≤ W * (21 * W ^ 3) := by gcongr
      _ = 21 * W ^ 4 := by ring
  have hg2 : ‖Λ.L1.g₂‖ ≤ 1260 * W ^ 4 := by
    rw [PeriodPair.g₂, norm_mul]; norm_num; linarith
  have hq : l ^ 2 = l - 1 + 3 * Λ.L1.g₂ / 4 := by
    have : elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l = -(1 + l) := rfl
    rw [this] at hc; linear_combination (3 : ℂ) * hc
  have hx : ‖l‖ ^ 2 ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
    rw [← norm_pow, hq]
    calc ‖l - 1 + 3 * Λ.L1.g₂ / 4‖ ≤ ‖l - 1‖ + ‖3 * Λ.L1.g₂ / 4‖ := norm_add_le _ _
      _ ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
        have := norm_sub_le l 1
        rw [norm_div, norm_mul]; norm_num at this ⊢; linarith
  have w_bound_by_b_pow4 : 0 ≤ W ^ 4 := by positivity
  have hl : ‖l‖ ≤ 2 + 945 * W ^ 4 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [norm_nonneg l]
  have : elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l = -(1 + l) := rfl
  rw [this, norm_neg]
  calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

end elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A Filter Topology

section Bounds

variable {l : ℂ} (Λ : lattice_relation_data l) (ℓ : ℕ) (i : Fin 4)

lemma sin_pi_periodic_integer (u : ℂ) (a : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * (u + a))‖ = ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  rw [mul_add, Complex.sin_add, mul_comm (Real.pi : ℂ) (a : ℂ), Complex.sin_int_mul_pi, mul_zero,
    add_zero, norm_mul]
  have := Complex.sin_sq_add_cos_sq ((a : ℂ) * Real.pi)
  rw [Complex.sin_int_mul_pi] at this
  have h2 : Complex.cos ((a : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3, mul_one]

lemma sin_pi_shifted_bound (ζ : ℂ) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i)) :
    ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * period_ratio_vector Λ i))‖ ≤
      Real.exp (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2)) := by
  refine (norm_sin_le_exp_im _).trans (Real.exp_le_exp.mpr ?_)
  have e : ((Real.pi : ℂ) * (ζ - k * period_ratio_vector Λ i)).im = Real.pi * (ζ.im - k * (period_ratio_vector Λ i).im) := by simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  have := integer_times_imaginary_bounded Λ ℓ i k hk
  have := abs_sub ζ.im (k * (period_ratio_vector Λ i).im)
  nlinarith [Real.pi_pos]

lemma kernel_global_bound (ζ : ℂ) :
    ‖finite_sin_product Λ ℓ i ζ‖ ≤ Real.exp ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2))) := by
  unfold finite_sin_product
  rw [norm_prod]
  calc _ ≤ ∏ _k ∈ Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i),
        Real.exp (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => sin_pi_shifted_bound Λ ℓ i ζ k hk)
    _ = _ := by rw [Finset.prod_const, finset_Icc_card_lattice_trigonometric_bounds, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma kernel_local_vanishing_bound (ζ obtain_laurent : ℂ) (h0 : Λ.half_periods i * obtain_laurent ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice)
    (hI0 : |obtain_laurent.im| < A.x0_2 ℓ + 2) (hd : ‖ζ - obtain_laurent‖ ≤ 1 / 2) :
    ‖finite_sin_product Λ ℓ i ζ‖ ≤
      30 * ‖ζ - obtain_laurent‖ * Real.exp ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2))) := by
  obtain ⟨a, b, hab⟩ := ((fin4_lattice_properties Λ i).2.1 _).mp h0
  have hz : obtain_laurent = a + b * period_ratio_vector Λ i := mul_left_cancel₀ (fin4_lattice_properties Λ i).1 hab
  have hb := imaginary_bound_implies_interval Λ ℓ i b (by rw [hz] at hI0; simpa using hI0)
  set B := Real.exp (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2))
  have hB1 : 1 ≤ B := Real.one_le_exp (by have := Real.pi_pos; unfold A.x0_2; positivity)
  unfold finite_sin_product
  rw [← Finset.mul_prod_erase _ _ hb, norm_mul, norm_prod]
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * (ζ - b * period_ratio_vector Λ i))‖ ≤ 30 * ‖ζ - obtain_laurent‖ := by
    have e : ζ - b * period_ratio_vector Λ i = (ζ - obtain_laurent) + a := by rw [hz]; ring
    rw [e, sin_pi_periodic_integer]
    refine (sin_pi_mul_upper_bound _ (1 / 2) hd).trans ?_
    have hp := Real.pi_lt_d2
    have he : Real.exp (Real.pi * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have e2_intertwining : Real.exp 2 ≤ 7.39 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.pi * Real.exp (Real.pi * (1 / 2)) ≤ 30 := by nlinarith [Real.pi_pos, Real.exp_pos (Real.pi * (1 / 2))]
    nlinarith [norm_nonneg (ζ - obtain_laurent)]
  have h2 : ∏ k ∈ (Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i)).erase b,
      ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * period_ratio_vector Λ i))‖ ≤
        Real.exp ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2))) := by
    calc _ ≤ ∏ _k ∈ (Finset.Icc (-(A.power_bound_property Λ ℓ i : ℤ)) (A.power_bound_property Λ ℓ i)).erase b, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun k hk => sin_pi_shifted_bound Λ ℓ i ζ k (Finset.mem_of_mem_erase hk))
      _ = B ^ (2 * A.power_bound_property Λ ℓ i) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hb, finset_Icc_card_lattice_trigonometric_bounds]; rfl
      _ ≤ B ^ (2 * A.power_bound_property Λ ℓ i + 1) := pow_le_pow_right₀ hB1 (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc _ ≤ 30 * ‖ζ - obtain_laurent‖ * Real.exp ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := rfl

lemma quotient_function_bound (ζ : ℂ) (hI : |ζ.im| ≤ A.x0_2 ℓ + 3 / 2) (hn : Λ.half_periods i * ζ ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice)
    (hℓ : 1 ≤ (ℓ : ℝ)) (hτ : ‖(Λ.main_existence_theorem_homogeneous_approximation_4 i).ω₂ / (Λ.main_existence_theorem_homogeneous_approximation_4 i).ω₁‖ ≤ ℓ) :
    ‖pushforward_3 Λ ℓ i ζ‖ ≤ Real.exp (2 * ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2)))) *
      (900 * ‖(Λ.main_existence_theorem_homogeneous_approximation_4 i).ω₁‖⁻¹ ^ 2 + 252 * (ℓ : ℝ) ^ 2 * ‖(Λ.main_existence_theorem_homogeneous_approximation_4 i).ω₁‖⁻¹ ^ 2 +
        ‖elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l‖ / 3) := by
  obtain ⟨hϖ, h_det_bound, deficiency_eq_one, h_main_bound_3⟩ := fin4_lattice_properties Λ i
  set L := Λ.main_existence_theorem_homogeneous_approximation_4 i with hL
  set ϖ := Λ.half_periods i with h_half_period_def
  set P := (2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2)) with h_p_def_4
  set W := ‖L.ω₁‖⁻¹ with hW
  have omega_bound : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (lattice_periods_nonzero L h_main_bound_3).1
  have h_w_nonneg : 0 ≤ W := by positivity
  have h_inv_bound : ‖ϖ‖⁻¹ ≤ W := inv_anti₀ omega_bound deficiency_eq_one
  have norm_pos_x : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
  obtain ⟨y, hy, h_directed⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0, L.lattice.zero_mem⟩ (ϖ * ζ)
  set z := ϖ * ζ - y with z_def
  have norm_nonneg_z : z ≠ 0 := fun h => hn (by rw [sub_eq_zero] at h; rw [h]; exact hy)
  have box_extension_bound : ∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖ := by
    intro w hw
    have h1 := Metric.infDist_le_dist_of_mem (x := ϖ * ζ) (Submodule.add_mem _ (show y ∈ L.lattice from hy) hw)
    rw [h_directed, dist_eq_norm, dist_eq_norm] at h1
    rw [z_def, show ϖ * ζ - y - w = ϖ * ζ - (y + w) by ring]; exact h1
  obtain ⟨-, ha, hP⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_approximation_result L h_main_bound_3 z norm_nonneg_z box_extension_bound
  have hwp : PeriodPair.weierstrassP L (ϖ * ζ) = PeriodPair.weierstrassP L z := by
    rw [z_def]; exact ((L.weierstrassP_sub_coe (ϖ * ζ) ⟨y, hy⟩)).symm
  have hmax : max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 := by
    have h1 := ha.trans hτ
    apply max_le <;> nlinarith [norm_nonneg (z / L.ω₁)]
  have hx : ‖Λ.shifted_weierstrass_p_weierstrass_height_lattice i (ϖ * ζ)‖ ≤ ‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l‖ / 3) := by
    unfold lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice
    rw [← hL, hwp]
    have t1 := norm_sub_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (-(1 / z ^ 2))
    have t2 : ‖PeriodPair.weierstrassP L z - elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l / 3‖ ≤
        ‖PeriodPair.weierstrassP L z‖ + ‖elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l‖ / 3 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
    have bound_on_bind_one_pow_height_bound_parameters : ‖PeriodPair.weierstrassP L z‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖z‖⁻¹ ^ 2 := by
      have := norm_add_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (1 / z ^ 2)
      rw [sub_add_cancel] at this
      calc _ ≤ _ := this
        _ = _ := by rw [one_div, norm_inv, norm_pow, inv_pow]
    have symplectic_action_implies_matrix_en : 252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * W ^ 2 ≤ 252 * (ℓ : ℝ) ^ 2 * W ^ 2 := by
      gcongr
    linarith
  have hS := kernel_global_bound Λ ℓ i ζ
  rw [← h_p_def_4] at hS
  have hS2 : ‖finite_sin_product Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add, sq]
    exact mul_le_mul hS hS (norm_nonneg _) (Real.exp_pos _).le
  have h_intro_115 : ‖finite_sin_product Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 900 * Real.exp (2 * P) * W ^ 2 := by
    by_cases hc : ‖ϖ‖ / 2 ≤ ‖z‖
    · have : ‖z‖⁻¹ ≤ 2 * W := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr norm_nonneg_z) (by positivity)]
        have : (2 * W)⁻¹ = ‖L.ω₁‖ / 2 := by rw [hW]; field_simp
        rw [this]; linarith
      have h4 : ‖z‖⁻¹ ^ 2 ≤ 4 * W ^ 2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
      nlinarith [Real.exp_pos (2 * P), sq_nonneg ‖finite_sin_product Λ ℓ i ζ‖, sq_nonneg W]
    · have hc' : ‖z‖ < ‖ϖ‖ / 2 := not_le.mp hc
      set obtain_laurent := y / ϖ with zeta_nonneg
      have hy0 : ϖ * obtain_laurent = y := by rw [zeta_nonneg]; field_simp
      have hd : ‖ζ - obtain_laurent‖ = ‖z‖ / ‖ϖ‖ := by
        rw [z_def, ← hy0, ← mul_sub, norm_mul]; field_simp
      have modular_difference_expression_derivative : ‖ζ - obtain_laurent‖ < 1 / 2 := by rw [hd, div_lt_iff₀ norm_pos_x]; linarith
      have hI0 : |obtain_laurent.im| < A.x0_2 ℓ + 2 := by
        have h1 := Complex.abs_im_le_norm (ζ - obtain_laurent)
        rw [Complex.sub_im] at h1
        have := abs_sub_abs_le_abs_sub obtain_laurent.im ζ.im
        rw [abs_sub_comm] at h1
        linarith
      have h_vanishing_bound_2 := kernel_local_vanishing_bound Λ ℓ i ζ obtain_laurent (by rw [hy0]; exact hy) hI0 modular_difference_expression_derivative.le
      rw [← h_p_def_4] at h_vanishing_bound_2
      have hz2 : ‖z‖ = ‖ϖ‖ * ‖ζ - obtain_laurent‖ := by rw [hd]; field_simp
      have hpos : 0 < ‖ζ - obtain_laurent‖ := by
        rw [hd]; exact div_pos (norm_pos_iff.mpr norm_nonneg_z) norm_pos_x
      have : ‖finite_sin_product Λ ℓ i ζ‖ * ‖z‖⁻¹ ≤ 30 * Real.exp P * W := by
        rw [hz2, mul_inv, ← mul_assoc]
        calc ‖finite_sin_product Λ ℓ i ζ‖ * ‖ϖ‖⁻¹ * ‖ζ - obtain_laurent‖⁻¹ = ‖finite_sin_product Λ ℓ i ζ‖ * ‖ζ - obtain_laurent‖⁻¹ * ‖ϖ‖⁻¹ := by ring
          _ ≤ 30 * Real.exp P * ‖ϖ‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, div_le_iff₀ hpos]
            have : 30 * ‖ζ - obtain_laurent‖ * Real.exp P = 30 * Real.exp P * ‖ζ - obtain_laurent‖ := by ring
            linarith
          _ ≤ 30 * Real.exp P * W := by gcongr
      have h5 := mul_le_mul this this (by positivity) (by positivity)
      rw [show 2 * P = P + P by ring, Real.exp_add]
      nlinarith
  unfold pushforward_3
  rw [if_neg hn, norm_mul, norm_pow]
  calc ‖finite_sin_product Λ ℓ i ζ‖ ^ 2 * ‖Λ.shifted_weierstrass_p_weierstrass_height_lattice i (ϖ * ζ)‖
      ≤ ‖finite_sin_product Λ ℓ i ζ‖ ^ 2 * (‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l‖ / 3)) := by gcongr
    _ = ‖finite_sin_product Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 +
          ‖finite_sin_product Λ ℓ i ζ‖ ^ 2 * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l‖ / 3) := by ring
    _ ≤ 900 * Real.exp (2 * P) * W ^ 2 +
          Real.exp (2 * P) * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l‖ / 3) := by
        gcongr
    _ = _ := by ring

end Bounds

end elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A Filter Topology

lemma real_polynomial_inequality_lattice_trigonometric_bounds (ℓ Y K x : ℝ) (hl : 46000 ≤ ℓ) (hY : 100 ≤ Y) (hK : 2 * K + 1 ≤ 5 * ℓ * Y)
    (hx : 0 ≤ x) (hx' : x ≤ Y + 3 / 2) :
    2 * ((2 * K + 1) * (Real.pi * (x + Y + 2))) + 3 * ℓ ≤ 71 * ℓ * Y ^ 2 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h0 : Real.pi * (x + Y + 2) ≤ 3.15 * (2 * Y + 3.5) := by nlinarith
  have h1 : (2 * K + 1) * (Real.pi * (x + Y + 2)) ≤ (5 * ℓ * Y) * (3.15 * (2 * Y + 3.5)) :=
    mul_le_mul hK h0 (by positivity) (by positivity)
  have h2 : 110.25 * Y + 3 ≤ 8 * Y ^ 2 := by nlinarith
  have h3 : ℓ * (110.25 * Y + 3) ≤ ℓ * (8 * Y ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma exponential_dominance_inequality (ℓ W tau_le_W A : ℝ) (hl : 46000 ≤ ℓ) (hW : 0 ≤ W) (hW' : W ≤ Real.exp (ℓ / 100))
    (implies_sum_bounds : 0 ≤ tau_le_W) (h_coeff_le_exp : tau_le_W ≤ Real.exp (ℓ / 100)) (hA : A ≤ 3 + 1260 * tau_le_W ^ 4) :
    900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ Real.exp (3 * ℓ) := by
  set Q := Real.exp ℓ with hQ
  have h_q_plus_one_bound : 46001 ≤ Q := by have := Real.add_one_le_exp ℓ; linarith
  have inv_decomp_hypotheses : W ^ 2 ≤ Q := by
    calc W ^ 2 ≤ Real.exp (ℓ / 100) ^ 2 := pow_le_pow_left₀ hW hW' 2
      _ = Real.exp (ℓ / 50) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have w_bound_by_b_pow4 : tau_le_W ^ 4 ≤ Q := by
    calc tau_le_W ^ 4 ≤ Real.exp (ℓ / 100) ^ 4 := pow_le_pow_left₀ implies_sum_bounds h_coeff_le_exp 4
      _ = Real.exp (ℓ / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have path_extension_with_constraints : ℓ ^ 2 ≤ 4 * Q := by
    have h1 := Real.add_one_le_exp (ℓ / 2)
    have h2 : Real.exp (ℓ / 2) ^ 2 = Q := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
    nlinarith [Real.exp_pos (ℓ / 2)]
  have h3 : Real.exp (3 * ℓ) = Q ^ 3 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have sq_nonneg_w : 0 ≤ W ^ 2 := sq_nonneg W
  have h4 : 252 * ℓ ^ 2 * W ^ 2 ≤ 252 * (4 * Q) * Q := by gcongr
  have coeff_map_2 : A / 3 ≤ 1 + 420 * Q := by linarith
  have hsum : 900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ 1008 * Q ^ 2 + 1320 * Q + 1 := by nlinarith
  have h5 : 46001 * Q ^ 2 ≤ Q ^ 3 := by
    rw [pow_succ Q 2]; nlinarith [sq_nonneg Q]
  nlinarith

end elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.A elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds Filter Topology

theorem lattice_trigonometric_bounds.main_theorem_weierstrass_period_bounds (h2_applied : elliptic_torsion_conjecture.weierstrass_period_bounds.A.omega_exponential_bound) (h2f : elliptic_torsion_conjecture.weierstrass_period_bounds.A.period_ratio_bound_weierstrass_function_properties) : elliptic_torsion_conjecture.weierstrass_period_bounds.A.prop_differentiability_and_growth := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h_lower_bound_l
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  obtain ⟨e1, e2⟩ := h2_applied l Λ ℓ K1 ι l1 r H
  have hg := ratio_bound_implies_condition Λ ℓ (by linarith) t1 t2 i
  have hc := count_scaled Λ ℓ H.h_lower_bound_l i hg
  have alg_indep_result_3 : ‖(Λ.main_existence_theorem_homogeneous_approximation_4 i).ω₂ / (Λ.main_existence_theorem_homogeneous_approximation_4 i).ω₁‖ ≤ ℓ := by
    fin_cases i <;> first | simpa [lattice_relation_data.main_existence_theorem_homogeneous_approximation_4] using t1 | simpa [lattice_relation_data.main_existence_theorem_homogeneous_approximation_4] using t2
  have h_bound_108 : ‖(Λ.main_existence_theorem_homogeneous_approximation_4 i).ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) := by
    fin_cases i <;> first | simpa [lattice_relation_data.main_existence_theorem_homogeneous_approximation_4] using e1 | simpa [lattice_relation_data.main_existence_theorem_homogeneous_approximation_4] using e2
  have hY : 100 ≤ A.x0_2 ℓ := by
    unfold A.x0_2; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  have hC := exponential_dominance_inequality ℓ _ _ _ hl (by positivity) h_bound_108 (by positivity) e1 (norm_bound_lattice_trigonometric_bounds Λ)
  have hϖ := (fin4_lattice_properties Λ i).1
  refine ⟨fun ζ hζ => (quotient_function_differentiable Λ ℓ i ζ (by have : |ζ.im| ≤ A.x0_2 ℓ + 1 := hζ; linarith)).differentiableWithinAt,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have hS := kernel_global_bound Λ ℓ i ζ
    have hN := real_polynomial_inequality_lattice_trigonometric_bounds ℓ (A.x0_2 ℓ) (A.power_bound_property Λ ℓ i) |ζ.im| hl hY hc (abs_nonneg _) (by linarith)
    calc ‖finite_sin_product Λ ℓ i ζ‖ ^ 2 ≤ Real.exp ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Real.exp (2 * ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.x0_2 ℓ + 2)))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hcont := (quotient_function_differentiable Λ ℓ i ζ (by linarith)).continuousAt
    have htend : Tendsto (fun z => ‖pushforward_3 Λ ℓ i z‖) (𝓝[≠] ζ) (𝓝 ‖pushforward_3 Λ ℓ i ζ‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ ζ := self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[≠] ζ, Λ.half_periods i * z ∉ ((Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice : Set ℂ) \ {Λ.half_periods i * ζ} :=
      nhdsWithin_le_nhds (lattice_point_isolated Λ i ζ)
    have h3 : ∀ᶠ z in 𝓝[≠] ζ, |z.im| < A.x0_2 ℓ + 3 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
        continuousAt_const (by have : |ζ.im| ≤ A.x0_2 ℓ + 1 := hζ; show |ζ.im| < _; linarith))
    refine le_of_tendsto htend ?_
    filter_upwards [h1, h2, h3] with z kernel_nonzero hnl hasFDeriv_im_of_hasDerivAt
    have hn : Λ.half_periods i * z ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice :=
      fun hm => hnl ⟨hm, fun he => kernel_nonzero (mul_left_cancel₀ hϖ he)⟩
    have hb := quotient_function_bound Λ ℓ i z hasFDeriv_im_of_hasDerivAt.le hn (by linarith) alg_indep_result_3
    have hN := real_polynomial_inequality_lattice_trigonometric_bounds ℓ (A.x0_2 ℓ) (A.power_bound_property Λ ℓ i) |z.im| hl hY hc (abs_nonneg _) hasFDeriv_im_of_hasDerivAt.le
    refine hb.trans ?_
    calc _ ≤ Real.exp (2 * ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|z.im| + A.x0_2 ℓ + 2)))) *
          Real.exp (3 * ℓ) := by gcongr
      _ = Real.exp (2 * ((2 * A.power_bound_property Λ ℓ i + 1) * (Real.pi * (|z.im| + A.x0_2 ℓ + 2))) + 3 * ℓ) := by
          rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hN

end elliptic_torsion_conjecture.weierstrass_period_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A Filter Topology

section local_height

variable {l : ℂ} (Λ : lattice_relation_data l) (ℓ : ℕ)

lemma ev_ratio_norm_bound (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.half_periods i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := lattice_periods_nonzero _ Λ.nondegenerate_kernel_trivial
  obtain ⟨box_power, box_scalar_multiple⟩ := lattice_periods_nonzero _ Λ.transition_matrix_injective
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.nondegenerate_kernel_trivial.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have rho_inv_mul_eq_one : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.transition_matrix_injective.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr box_power), one_mul] at this; exact this
  have implication_chain_14 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (elliptic_torsion_conjecture.weierstrass_period_bounds.exponential_sum_gap_holds Λ.L2 Λ.transition_matrix_injective).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.omega1_relation.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : inv_sq Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have h_prime_2 : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |inv_sq Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ h_prime_2]
    linarith
  have h_m_zero_one := hM 0 1
  have hm_unit := hM 1 1
  fin_cases i <;> simp only [ev, lattice_relation_data.half_periods, lattice_relation_data.period_matrix_col1, lattice_relation_data.period_matrix] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr box_scalar_multiple
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

lemma imaginary_part_shift_bound (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4)
    (t s : ℂ) (hs : ‖s‖ ≤ 1) : |(epsilon_M Λ ℓ i t s).im| ≤ |t.im| + 1 := by
  have h1 := ev_ratio_norm_bound Λ ℓ hM hℓ i
  have e : (epsilon_M Λ ℓ i t s).im = t.im + (s * (ev Λ ℓ i / Λ.half_periods i)).im := by
    simp only [epsilon_M]; rw [mul_div_assoc]; simp
  rw [e]
  have h2 := Complex.abs_im_le_norm (s * (ev Λ ℓ i / Λ.half_periods i))
  rw [norm_mul] at h2
  have h3 : ‖s‖ * ‖ev Λ ℓ i / Λ.half_periods i‖ ≤ 1 := by nlinarith [norm_nonneg s, norm_nonneg (ev Λ ℓ i / Λ.half_periods i)]
  have := abs_add_le t.im (s * (ev Λ ℓ i / Λ.half_periods i)).im
  linarith

lemma mv_poly_composition_differentiable (F : MvPolynomial (Fin 4) ℤ) (g : ℂ → ℂ) (h : ℂ → ℂ) (x : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x)
    (hX : ∀ i, DifferentiableAt ℂ (pushforward_3 Λ ℓ i) (epsilon_M Λ ℓ i (g x) (h x))) :
    DifferentiableAt ℂ (fun y => multivariate_construction Λ ℓ F (g y) (h y)) x := by
  have hz : ∀ i, DifferentiableAt ℂ (fun y => epsilon_M Λ ℓ i (g y) (h y)) x := fun i => by
    unfold epsilon_M; fun_prop
  have hS : ∀ i, DifferentiableAt ℂ (fun y => finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i (g y) (h y))) x :=
    fun i => (function_differentiable Λ ℓ i _).comp x (hz i)
  have hX' : ∀ i, DifferentiableAt ℂ (fun y => pushforward_3 Λ ℓ i (epsilon_M Λ ℓ i (g y) (h y))) x :=
    fun i => by have := (hX i).comp x (hz i); exact this
  unfold multivariate_construction
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => ((hS i).pow _).mul ((hX' i).pow _)

lemma multivariate_polynomial_support_card_bound (F : MvPolynomial (Fin 4) ℤ) (total_coeff_degree : ∀ i, F.degreeOf i < power_fourteen ℓ) :
    F.support.card ≤ power_fourteen ℓ ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := F.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range (power_fourteen ℓ)) (fun m => (m : Fin 4 → ℕ))
    (fun m hm => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (total_coeff_degree i))
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset] at h
  simpa using h

lemma exp_growth_bound_for_large_n (ℓ : ℕ) (hl : 46000 ≤ ℓ) :
    (power_fourteen ℓ ^ 4 : ℝ) * 2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ * Real.exp (71 * ℓ * A.x0_2 ℓ ^ 2) ^ (4 * power_fourteen ℓ) ≤ exp_half_product ℓ := by
  have hl' : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have h_proximity_bound : power_fourteen ℓ ^ 4 ≤ 2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ := by
    calc power_fourteen ℓ ^ 4 = ℓ ^ 56 := by unfold power_fourteen; ring
      _ ≤ (2 ^ ℓ) ^ 56 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 56
      _ = 2 ^ (56 * ℓ) := by rw [←     pow_mul, mul_comm]
      _ ≤ 2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ := by
        apply Nat.pow_le_pow_right     (by norm_num)
        unfold scaled_degree_bound_weierstrass_period_bounds power_fourteen
        have : 1 ≤ ℓ ^ 27 := Nat.one_le_pow _ _ (by omega)
        calc 56 * ℓ ≤ 56 * ℓ * ℓ ^     27 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * 10 ^ 5 * (ℓ ^ 14)    ^ 2 := by ring_nf; omega
  have h_subspace_bound : (power_fourteen ℓ ^ 4 : ℝ) ≤ 2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ := by exact_mod_cast h_proximity_bound
  have h2 : (2 : ℝ) ^ scaled_degree_bound_weierstrass_period_bounds ℓ ≤ Real.exp (scaled_degree_bound_weierstrass_period_bounds ℓ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
  have hE : Real.exp (71 * ℓ * A.x0_2 ℓ ^ 2) ^ (4 * power_fourteen ℓ) =
      Real.exp ((4 * power_fourteen ℓ : ℕ) * (71 * ℓ * A.x0_2 ℓ ^ 2)) := by rw [Real.exp_nat_mul]
  rw [hE, exp_half_product]
  calc (power_fourteen ℓ ^ 4 : ℝ) * 2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ * Real.exp ((4 * power_fourteen ℓ : ℕ) * (71 * ℓ * A.x0_2 ℓ ^ 2))
      ≤ Real.exp (scaled_degree_bound_weierstrass_period_bounds ℓ) * Real.exp (scaled_degree_bound_weierstrass_period_bounds ℓ) * Real.exp ((4 * power_fourteen ℓ : ℕ) * (71 * ℓ * A.x0_2 ℓ ^ 2)) := by
        have hA : (power_fourteen ℓ ^ 4 : ℝ) * 2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ ≤ Real.exp (scaled_degree_bound_weierstrass_period_bounds ℓ) * Real.exp (scaled_degree_bound_weierstrass_period_bounds ℓ) :=
          mul_le_mul (h_subspace_bound.trans h2) h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (2 * scaled_degree_bound_weierstrass_period_bounds ℓ + (4 * power_fourteen ℓ : ℕ) * (71 * ℓ * A.x0_2 ℓ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (sq_2 ℓ * scaled_degree_bound_weierstrass_period_bounds ℓ / 2) := by
        apply Real.exp_le_exp.mpr
        unfold sq_2 A.x0_2 scaled_degree_bound_weierstrass_period_bounds power_fourteen
        push_cast
        have hd : (0 : ℝ) ≤ (ℓ : ℝ) ^ 28 := by positivity
        have : (4 * (ℓ : ℝ) ^ 14) * (71 * ℓ * ((ℓ : ℝ) ^ 7) ^ 2) = 284 * ℓ * (ℓ : ℝ) ^ 28 := by ring
        rw [this]
        have hu : ((ℓ : ℝ) ^ 14) ^ 2 = (ℓ : ℝ) ^ 28 := by ring
        rw [hu]
        have h5 : 4 * 10 ^ 5 + 284 * (ℓ : ℝ) ≤ 10 ^ 5 * ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 hd]

end local_height

end elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.A elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_trigonometric_bounds Filter Topology

theorem lattice_trigonometric_bounds.main_result_under_hypotheses_weierstrass_period_bounds (h2_applied : elliptic_torsion_conjecture.weierstrass_period_bounds.A.omega_exponential_bound) (h2f : elliptic_torsion_conjecture.weierstrass_period_bounds.A.period_ratio_bound_weierstrass_function_properties) (h2g : elliptic_torsion_conjecture.weierstrass_period_bounds.A.matrix_entry_bound_weierstrass_function_properties) :
    elliptic_torsion_conjecture.weierstrass_period_bounds.A.prop_smoothness_and_periodicity := by
  intro l Λ ℓ K1 _ _ ι l1 r H F total_coeff_degree h_deg
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.h_lower_bound_l
  have hℓ : (1 : ℝ) ≤ ℓ := by linarith
  have hM := h2g l Λ ℓ K1 ι l1 r H
  have norm_bound_5 := lattice_trigonometric_bounds.main_theorem_weierstrass_period_bounds h2_applied h2f l Λ ℓ K1 ι l1 r H
  have hX : ∀ i (t s : ℂ), |t.im| ≤ A.x0_2 ℓ → ‖s‖ ≤ 1 →
      DifferentiableAt ℂ (pushforward_3 Λ ℓ i) (epsilon_M Λ ℓ i t s) := fun i t s ht hs =>
    quotient_function_differentiable Λ ℓ i _ (by have := imaginary_part_shift_bound Λ ℓ hM hℓ i t s hs; linarith)
  refine ⟨fun s hs t ht => ?_, fun t ht s hs => ?_, fun t s => ?_, fun t s ht hs => ?_⟩
  · exact (mv_poly_composition_differentiable Λ ℓ F (fun y => y) (fun _ => s) t differentiableAt_id (differentiableAt_const _)
      (fun i => hX i t s ht hs)).differentiableWithinAt
  · have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact (mv_poly_composition_differentiable Λ ℓ F (fun _ => t) (fun y => y) s (differentiableAt_const _) differentiableAt_id
      (fun i => hX i t s ht hs')).differentiableWithinAt
  · unfold multivariate_construction
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : epsilon_M Λ ℓ i (t + 1) s = epsilon_M Λ ℓ i t s + 1 := by simp only [epsilon_M]; ring
    rw [e, pow_mul, pow_mul, square_periodicity, unit_periodicity]
  · set E := Real.exp (71 * ℓ * A.x0_2 ℓ ^ 2)
    have fourier_parity : 1 ≤ E := Real.one_le_exp (by unfold A.x0_2; positivity)
    have hb : ∀ i, ‖finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s)‖ ^ 2 ≤ E ∧ ‖pushforward_3 Λ ℓ i (epsilon_M Λ ℓ i t s)‖ ≤ E :=
      fun i => (norm_bound_5 i).2 _ (by have := imaginary_part_shift_bound Λ ℓ hM hℓ i t s hs; linarith)
    unfold multivariate_construction
    refine (norm_sum_le _ _).trans ?_
    have log_height_bound_2 : ∀ m ∈ F.support, ‖((F.coeff m : ℤ) : ℂ) *
        ∏ i, finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s) ^ (2 * (power_fourteen ℓ - m i)) * pushforward_3 Λ ℓ i (epsilon_M Λ ℓ i t s) ^ m i‖ ≤
        2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ * E ^ (4 * power_fourteen ℓ) := by
      intro m hm
      rw [norm_mul, norm_prod]
      have hc : ‖((F.coeff m : ℤ) : ℂ)‖ ≤ 2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ := by
        rw [Complex.norm_intCast]; exact_mod_cast h_deg m
      have hp : ∏ i, ‖finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s) ^ (2 * (power_fourteen ℓ - m i)) *
          pushforward_3 Λ ℓ i (epsilon_M Λ ℓ i t s) ^ m i‖ ≤ ∏ _i : Fin 4, E ^ power_fourteen ℓ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hmi : m i ≤ power_fourteen ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (total_coeff_degree i).le
        rw [norm_mul, norm_pow, norm_pow, pow_mul]
        calc (‖finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s)‖ ^ 2) ^ (power_fourteen ℓ - m i) * ‖pushforward_3 Λ ℓ i (epsilon_M Λ ℓ i t s)‖ ^ m i
            ≤ E ^ (power_fourteen ℓ - m i) * E ^ m i := by
              gcongr
              · exact (hb i).1
              · exact (hb i).2
          _ = E ^ power_fourteen ℓ := by rw [← pow_add, Nat.sub_add_cancel hmi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (power_fourteen ℓ) 4] at hp
      exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc _ ≤ ∑ _m ∈ F.support, (2 : ℝ) ^ scaled_degree_bound_weierstrass_period_bounds ℓ * E ^ (4 * power_fourteen ℓ) := Finset.sum_le_sum log_height_bound_2
      _ = F.support.card * (2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ * E ^ (4 * power_fourteen ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (power_fourteen ℓ ^ 4 : ℕ) * (2 ^ scaled_degree_bound_weierstrass_period_bounds ℓ * E ^ (4 * power_fourteen ℓ)) := by
          gcongr; exact_mod_cast multivariate_polynomial_support_card_bound ℓ F total_coeff_degree
      _ ≤ exp_half_product ℓ := by push_cast; rw [← mul_assoc]; exact exp_growth_bound_for_large_n ℓ H.h_lower_bound_l

end elliptic_torsion_conjecture.weierstrass_period_bounds
