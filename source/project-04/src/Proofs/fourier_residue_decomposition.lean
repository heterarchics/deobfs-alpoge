module
public import Proofs.qparam_series_summability
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section
namespace valuation_height_bounds_4

open UpperHalfPlane

private lemma qParam_shift_decomposition {N l : ℕ} (hN : 0 < N) (hl : 0 < l) (τ : ℂ) (j : ℕ) :
    Function.Periodic.qParam N ((τ + N * j) / l) =
      Complex.exp (2 * Real.pi * Complex.I * j / l) * Function.Periodic.qParam (l * N) τ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma qParam_shift_power_l {N l : ℕ} (hN : 0 < N) (hl : 0 < l) (τ : ℂ) (j : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * j / l) * Function.Periodic.qParam (l * N) τ) ^ l =
      Function.Periodic.qParam N τ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_add, ← Complex.exp_nat_mul]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨j, ?_⟩
  push_cast
  field_simp
  ring

private lemma ofComplex_shift_coeq {N l : ℕ} (hl : 0 < l) (τ : ℍ) (j : ℕ) :
    ((ofComplex (((τ : ℂ) + N * j) / l) : ℍ) : ℂ) = ((τ : ℂ) + N * j) / l := by
  have hasFDeriv_im_of_hasDerivAt : 0 < (((τ : ℂ) + N * j) / l).im := by
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    simpa [Complex.div_natCast_im] using div_pos τ.im_pos hl'
  rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]

private lemma summable_series_mod_l_decomposition {l : ℕ} (hl : 0 < l) {c : ℕ → ℂ} {X : ℂ}
    (hs : Summable fun n => ‖c n * X ^ n‖) :
    ∑' n, c n * X ^ n = ∑ r : Fin l, X ^ (r : ℕ) * ∑' s, c (l * s + r) * (X ^ l) ^ s := by
  have : NeZero l := ⟨hl.ne'⟩
  set e : Fin l × ℕ ≃ ℕ := (Equiv.prodComm (Fin l) ℕ).trans (Nat.divModEquiv l).symm
    with he
  have hsum := (e.hasSum_iff.mpr hs.of_norm.hasSum)
  have last_component_3 : ∀ r : Fin l, HasSum (fun s => (fun n => c n * X ^ n) (e (r, s)))
      (X ^ (r : ℕ) * ∑' s, c (l * s + r) * (X ^ l) ^ s) := by
    intro r
    have hinj : Function.Injective fun s : ℕ => l * s + (r : ℕ) := by
      intro a b hab
      simpa [hl.ne'] using hab
    have hsub : Summable fun s => c (l * s + r) * (X ^ l) ^ s * X ^ (r : ℕ) := by
      refine ((hs.comp_injective hinj).of_norm).congr fun s => ?_
      rw [pow_add, pow_mul]
      ring
    have h_support_subset_2 : Summable fun s => c (l * s + r) * (X ^ l) ^ s := by
      by_cases hX : X = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun s hs0 => ?_
        have : s ≠ 0 := by simpa using hs0
        simp [hX, hl.ne', this]
      · simpa [mul_assoc, hX] using hsub.mul_right (X ^ (r : ℕ))⁻¹
    have key : (fun s => (fun n => c n * X ^ n) (e (r, s))) =
        fun s => X ^ (r : ℕ) * (c (l * s + r) * (X ^ l) ^ s) := by
      funext s
      simp only [he, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Nat.divModEquiv_symm_apply]
      rw [show s * l + (r : ℕ) = l * s + r by ring, pow_add, pow_mul]
      ring
    rw [key]
    exact h_support_subset_2.hasSum.mul_left _
  exact ((hsum.prod_fiberwise last_component_3).unique (hasSum_fintype _)).trans rfl

private lemma qParam_subseries_summable {N A l : ℕ} (hN : 0 < N) (hl : 0 < l) {F : ℍ → ℂ} {c : ℕ → ℂ}
    (h : qexp_weakly_holomorphic N (l * A) F c) (r : ℕ) (τ : ℍ) :
    Summable fun s => ‖c (l * s + r) * Function.Periodic.qParam N τ ^ s‖ := by
  set σ : ℍ := ofComplex (((τ : ℂ) + N * (0 : ℕ)) / l)
  set X := Function.Periodic.qParam N σ
  have hX : X = Complex.exp (2 * Real.pi * Complex.I * (0 : ℕ) / l) *
      Function.Periodic.qParam (l * N) τ := by
    simp only [X, σ, ofComplex_shift_coeq hl τ 0]
    exact qParam_shift_decomposition hN hl τ 0
  have h_aeval_zero_2 : X ^ l = Function.Periodic.qParam N τ := by rw [hX]; exact qParam_shift_power_l hN hl τ 0
  have h_log_height_nonneg_3 : X ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hinj : Function.Injective fun s : ℕ => l * s + r := by
    intro a b hab
    simpa [hl.ne'] using hab
  have hsub := (h.q_expansion_summable hN σ).comp_injective hinj
  have hpos : 0 < ‖X‖ ^ r := pow_pos (norm_pos_iff.mpr h_log_height_nonneg_3) r
  refine (hsub.mul_right (‖X‖ ^ r)⁻¹).congr fun s => ?_
  simp only [Function.comp_apply, ← h_aeval_zero_2, norm_mul, norm_pow]
  simp only [X] at hpos ⊢
  rw [pow_add, pow_mul]
  field_simp

theorem fourier_coefficient_residue_decomposition {N A l : ℕ} (hN : 0 < N) (hl : 0 < l) {F : ℍ → ℂ} {c : ℕ → ℂ}
    (h : qexp_weakly_holomorphic N (l * A) F c) (r : ℕ) :
    qexp_weakly_holomorphic N A (q_series_shifted N A l r c) fun s => c (l * s + r) := by
  refine ⟨?_, fun τ => ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    have hq : Differentiable ℂ (Function.Periodic.qParam (N : ℝ)) :=
      Function.Periodic.differentiable_qParam
    have hT : DifferentiableOn ℂ
        (fun w => ∑' s, c (l * s + r) * Function.Periodic.qParam N w ^ s) {z | 0 < z.im} := by
      intro z hz
      have hz' : 0 < z.im := hz
      set τ₀ : ℍ := ⟨(z.im / 2 : ℝ) * Complex.I, by simpa using half_pos hz'⟩
      have hU : IsOpen {w : ℂ | z.im / 2 < w.im} :=
        isOpen_lt continuous_const Complex.continuous_im
      have hD := Complex.differentiableOn_tsum_of_summable_norm
        (F := fun s w => c (l * s + r) * Function.Periodic.qParam N w ^ s)
        (qParam_subseries_summable hN hl h r τ₀)
        (fun s => ((hq.pow s).const_mul (c (l * s + r))).differentiableOn) hU
        (fun s w hw => by
          have hw' : z.im / 2 < w.im := hw
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          gcongr
          rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_le_exp]
          have hN' : (0 : ℝ) < N := by exact_mod_cast hN
          have : (τ₀ : ℂ).im = z.im / 2 := by simp [τ₀]
          rw [this, div_le_div_iff_of_pos_right hN']
          nlinarith [Real.pi_pos])
      exact (hD.differentiableAt (hU.mem_nhds (half_lt_self hz'))).differentiableWithinAt
    have hinv :
        DifferentiableOn ℂ (fun w => (Function.Periodic.qParam N w ^ A)⁻¹) {z | 0 < z.im} :=
      ((hq.pow A).differentiableOn).inv fun w _ =>
        pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)
    refine (hinv.mul hT).congr fun w hw => ?_
    simp only [Function.comp_apply, q_series_shifted, ofComplex_apply_of_im_pos hw]
    rfl
  · have zero_character_bounded_denominator : Function.Periodic.qParam N τ ^ A ≠ 0 :=
      pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)
    rw [q_series_shifted, mul_inv_cancel_left₀ zero_character_bounded_denominator]
    exact (qParam_subseries_summable hN hl h r τ).of_norm.hasSum

theorem qexp_weakly_holomorphic.fourier_expansion_shifted_argument {N A l : ℕ} (hN : 0 < N) (hl : 0 < l) {F : ℍ → ℂ}
    {c : ℕ → ℂ} (h : qexp_weakly_holomorphic N (l * A) F c) (τ : ℍ) (j : ℕ) :
    F (ofComplex (((τ : ℂ) + N * j) / l)) = ∑ r : Fin l,
      (Complex.exp (2 * Real.pi * Complex.I * j / l) *
        Function.Periodic.qParam (l * N) τ) ^ (r : ℕ) * q_series_shifted N A l r c τ := by
  set σ : ℍ := ofComplex (((τ : ℂ) + N * j) / l)
  set X := Function.Periodic.qParam N σ
  have hX : X = Complex.exp (2 * Real.pi * Complex.I * j / l) *
      Function.Periodic.qParam (l * N) τ := by
    simp only [X, σ, ofComplex_shift_coeq hl τ j]
    exact qParam_shift_decomposition hN hl τ j
  have h_aeval_zero_2 : X ^ l = Function.Periodic.qParam N τ := by rw [hX]; exact qParam_shift_power_l hN hl τ j
  have zero_character_bounded_denominator : Function.Periodic.qParam N τ ^ A ≠ 0 :=
    pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)
  have hsplit := summable_series_mod_l_decomposition hl (h.q_expansion_summable hN σ)
  have hF : X ^ (l * A) * F σ = ∑' n, c n * X ^ n := (h.2 σ).tsum_eq.symm
  rw [hsplit, pow_mul, h_aeval_zero_2] at hF
  rw [← hX]
  calc F σ = (Function.Periodic.qParam N τ ^ A)⁻¹ *
        (Function.Periodic.qParam N τ ^ A * F σ) := by
        rw [inv_mul_cancel_left₀ zero_character_bounded_denominator]
    _ = _ := by
        rw [hF, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [q_series_shifted]
        ring

end valuation_height_bounds_4
