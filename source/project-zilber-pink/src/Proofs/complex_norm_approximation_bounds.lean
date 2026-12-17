import Mathlib
import Proofs.abc_approximation_bounds
import Proofs.coverable_bound_monotonicity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_counting_estimates

open Metric

theorem complex_norm_bound_by_real_parts {u u0 : ℂ} {s : ℝ} (hasFDeriv_re_of_hasDerivAt : |u.re - u0.re| < s)
    (hasFDeriv_im_of_hasDerivAt : |u.im - u0.im| < s) : ‖u - u0‖ < 2 * s := by
  have h := Complex.norm_le_abs_re_add_abs_im (u - u0)
  simp only [Complex.sub_re, Complex.sub_im] at h
  linarith

theorem same_floor_implies_close_abc_counting_estimates {x y s : ℝ} (hs : 0 < s) (h : ⌊x / s⌋ = ⌊y / s⌋) :
    |x - y| < s := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1
  exact h1

end abc_analytic_foundation.A.abc_counting_estimates

namespace abc_analytic_foundation.A

open Metric abc_analytic_foundation.A.abc_counting_estimates

theorem approximation_transfer_to_covering_holds : abc_analytic_foundation.A.etale_subring_valuation := by
  intro ι _ J _ c F U ζ h σ r η hh hσ hr hη hU hF hc
  set s := r * σ * h / 2 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨S1, hS1, h_floor_range⟩ := floor_finite_range s (-(2 * h)) (2 * h) hs0
  let f : ℂ → ℤ × ℤ := fun u => (⌊(u.re - ζ.re) / s⌋, ⌊(u.im - ζ.im) / s⌋)
  have hf : ∀ u ∈ U, f u ∈ S1 ×ˢ S1 := by
    intro u hu
    have hd : ‖u - ζ‖ < 2 * h := by simpa [dist_eq_norm] using hU hu
    have hasFDeriv_re_of_hasDerivAt := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm (u - ζ)) hd)
    have hasFDeriv_im_of_hasDerivAt := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm (u - ζ)) hd)
    simp only [Complex.sub_re, Complex.sub_im] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    exact Finset.mem_product.2 ⟨h_floor_range _ hasFDeriv_re_of_hasDerivAt.1.le hasFDeriv_re_of_hasDerivAt.2.le, h_floor_range _ hasFDeriv_im_of_hasDerivAt.1.le hasFDeriv_im_of_hasDerivAt.2.le⟩
  have hcard : ((S1 ×ˢ S1).card : ℝ) ≤ (8 / (r * σ) + 2) ^ 2 := by
    have e : max (2 * h - -(2 * h)) 0 / s = 8 / (r * σ) := by
      rw [max_eq_left (by linarith), hs]
      field_simp
      ring
    rw [e] at hS1
    rw [Finset.card_product, Nat.cast_mul, sq]
    exact mul_le_mul hS1 hS1 (Nat.cast_nonneg _) (by positivity)
  have key := fiber_product_bound_abc_counting_estimates c r η U f (S1 ×ˢ S1) _ 1 hf hcard zero_le_one ?_
  · simpa using key
  intro l _
  apply base_case_bound_one
  rcases Set.eq_empty_or_nonempty {u | u ∈ U ∧ f u = l} with he | ⟨u0, h_u0_in_set, h_u0_mem⟩
  · right
    rw [he]
    exact Set.subsingleton_empty
  left
  set k : ℂ := ((σ * h : ℝ) : ℂ) with hk
  have transition_matrix_existence : k ≠ 0 := by
    rw [hk]
    exact_mod_cast (mul_pos hσ hh).ne'
  have main_result_q_submodule_and_formal_series : ‖k‖ = σ * h := by
    rw [hk, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hσ hh)]
  refine ⟨fun u => (u - u0) / k, fun a q => ((‖F a u0‖ : ℂ))⁻¹ • F a (u0 + k * q), ?_, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨_, huf⟩
    have e := huf.trans h_u0_mem.symm
    simp only [f, Prod.mk.injEq] at e
    have h1 := same_floor_implies_close_abc_counting_estimates hs0 e.1
    have h2 := same_floor_implies_close_abc_counting_estimates hs0 e.2
    simp only [sub_sub_sub_cancel_right] at h1 h2
    have h3 := complex_norm_bound_by_real_parts h1 h2
    rw [norm_div, main_result_q_submodule_and_formal_series, div_le_iff₀ (mul_pos hσ hh)]
    nlinarith
  · intro a
    have hmaps : Set.MapsTo (fun q : ℂ => u0 + k * q) (ball 0 1) (ball u0 (σ * h)) := by
      intro q hq
      rw [mem_ball, dist_eq_norm] at hq ⊢
      rw [add_sub_cancel_left, norm_mul, main_result_q_submodule_and_formal_series]
      simp only [sub_zero] at hq
      nlinarith [mul_pos hσ hh, norm_nonneg q]
    have hd : DifferentiableOn ℂ (fun q : ℂ => u0 + k * q) (ball 0 1) :=
      ((differentiable_const u0).add ((differentiable_const k).mul differentiable_id)).differentiableOn
    exact DifferentiableOn.const_smul ((hF u0 h_u0_in_set a).1.comp hd hmaps) ((‖F a u0‖ : ℂ))⁻¹
  · intro a q hq
    have hq' : u0 + k * q ∈ ball u0 (σ * h) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, main_result_q_submodule_and_formal_series]
      rw [mem_ball, dist_eq_norm, sub_zero] at hq
      nlinarith [mul_pos hσ hh, norm_nonneg q]
    have hF0 : 0 < ‖F a u0‖ := norm_pos_iff.2 (hF u0 h_u0_in_set a).2.1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF0,
      inv_mul_le_iff₀ hF0]
    linarith [(hF u0 h_u0_in_set a).2.2 _ hq']
  · intro a
    have hF0 : 0 < ‖F a u0‖ := norm_pos_iff.2 (hF u0 h_u0_in_set a).2.1
    beta_reduce
    rw [mul_zero, add_zero, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hF0, inv_mul_cancel₀ hF0.ne']
  · rintro u ⟨h_u_exists_3, _⟩ a
    obtain ⟨lam, is_homogeneous_2⟩ := hc u h_u_exists_3 u0 h_u0_in_set a
    have hF0 : 0 < ‖F a u0‖ := norm_pos_iff.2 (hF u0 h_u0_in_set a).2.1
    refine ⟨((‖F a u0‖ : ℂ))⁻¹ * lam, ?_⟩
    have e : u0 + k * ((u - u0) / k) = u := by
      field_simp
      ring
    beta_reduce
    rw [e, mul_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hF0, inv_mul_le_iff₀ hF0]
    linarith

end abc_analytic_foundation.A
