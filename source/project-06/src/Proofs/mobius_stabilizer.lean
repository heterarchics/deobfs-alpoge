module
public import Proofs.j_invariant_sl2z
public import Proofs.modular_j_derivative

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem mobius_transform_derivative_valuation_height_bounds_5 (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + g 1 1 ≠ 0) :
    HasDerivAt (fun w : ℂ => ((g 0 0 : ℂ) * w + g 0 1) / ((g 1 0 : ℂ) * w + g 1 1))
      (1 / ((g 1 0 : ℂ) * z + g 1 1) ^ 2) z := by
  have det_bound_divisibility : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have h := (((hasDerivAt_id' z).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)).div
    (((hasDerivAt_id' z).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)) hz
  convert h using 1
  rw [mul_one, mul_one]
  nth_rewrite 1 [← det_bound_divisibility]
  ring

private theorem stabilizer_of_tau_is_pm_one {τ : ℍ} (h₀ : modular_j_invariant_ratio τ ≠ 0) (h₁ : modular_j_invariant_ratio τ ≠ 1728)
    {g : SL(2, ℤ)} (hg : g • τ = τ) : g = 1 ∨ g = -1 := by
  have hcoe : ∀ z : ℍ,
      ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
    intro z
    rw [coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have hden : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
    have h := denom_ne_zero (g : GL (Fin 2) ℝ) τ
    rwa [ModularGroup.denom_apply] at h
  have hfix : ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) = τ := by
    rw [← hcoe, hg]
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z : ℂ => modular_j_invariant_ratio (ofComplex z)) =ᶠ[𝓝 (τ : ℂ)]
      (fun z : ℂ => modular_j_invariant_ratio (ofComplex z)) ∘
        (fun w : ℂ => ((g 0 0 : ℂ) * w + g 0 1) / ((g 1 0 : ℂ) * w + g 1 1)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos] with z hz
    simp only [Function.comp_apply]
    rw [show ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) = ((g • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ)
      from (hcoe ⟨z, hz⟩).symm, ofComplex_apply, j_invariant_sl2z_invariance_valuation_height_bounds_5_2, ofComplex_apply_of_im_pos hz]
  have hcomp :=
    HasDerivAt.comp_of_eq (τ : ℂ) (derivative_of_j_invariant τ) (mobius_transform_derivative_valuation_height_bounds_5 g hden) hfix.symm
  have huniq := (derivative_of_j_invariant τ).unique (hcomp.congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2)
  have hΔ := ModularForm.discriminant_ne_zero τ
  have h_e4_ne_zero : ModularForm.E₄ τ ≠ 0 := by
    intro h
    apply h₀
    rw [modular_j_invariant_ratio, h]
    simp
  have h_e6_ne_zero : ModularForm.E₆ τ ≠ 0 := by
    intro h
    apply h₁
    have h' := j_invariant_minus_1728_formula_valuation_height_bounds_5_2 τ
    rw [h, zero_pow two_ne_zero, zero_div, sub_eq_zero] at h'
    exact h'
  have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hF : -(2 * π * Complex.I) * ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ /
      ModularForm.discriminant τ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hπ) (pow_ne_zero 2 h_e4_ne_zero)) h_e6_ne_zero) hΔ
  have hm : 1 / ((g 1 0 : ℂ) * τ + g 1 1) ^ 2 = 1 :=
    mul_left_cancel₀ hF (huniq.symm.trans (mul_one _).symm)
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hden), eq_comm, sq, mul_self_eq_one_iff] at hm
  have hc : g 1 0 = 0 := by
    have hasFDeriv_im_of_hasDerivAt : ((g 1 0 : ℂ) * τ + g 1 1).im = 0 := by
      rcases hm with h | h <;> rw [h] <;> simp
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, UpperHalfPlane.coe_im] at hasFDeriv_im_of_hasDerivAt
    exact_mod_cast (mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt).resolve_right τ.im_pos.ne'
  rw [hc, Int.cast_zero, zero_mul, zero_add] at hm hfix
  have hd : g 1 1 = 1 ∨ g 1 1 = -1 := by
    rcases hm with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have moller_character_formula : (g 1 1 : ℂ) ≠ 0 := by rcases hd with h | h <;> simp [h]
  rw [div_eq_iff moller_character_formula] at hfix
  have ha : g 0 0 = g 1 1 := by
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hfix
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, mul_zero, UpperHalfPlane.coe_im] at hasFDeriv_im_of_hasDerivAt
    rw [zero_add, mul_comm τ.im] at hasFDeriv_im_of_hasDerivAt
    exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' hasFDeriv_im_of_hasDerivAt
  have hb : g 0 1 = 0 := by
    rw [ha, mul_comm (τ : ℂ), add_eq_left] at hfix
    exact_mod_cast hfix
  rcases hd with hd | hd
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

theorem stabilizer_cardinality_two {τ : ℍ} (h₀ : modular_j_invariant_ratio τ ≠ 0) (h₁ : modular_j_invariant_ratio τ ≠ 1728) :
    Nat.card {g : SL(2, ℤ) // g • τ = τ} = 2 := by
  have kernel_nonzero : (1 : SL(2, ℤ)) ≠ -1 := by
    intro h
    have h' := congrArg (fun g : SL(2, ℤ) => g 0 0) h
    simp at h'
  have hiff : ∀ g : SL(2, ℤ), g • τ = τ ↔ g ∈ ({1, -1} : Finset SL(2, ℤ)) := by
    intro g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact stabilizer_of_tau_is_pm_one h₀ h₁
    · rintro (rfl | rfl)
      · exact one_smul _ _
      · rw [ModularGroup.SL_neg_smul, one_smul]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_pair kernel_nonzero]

end valuation_height_bounds_3
