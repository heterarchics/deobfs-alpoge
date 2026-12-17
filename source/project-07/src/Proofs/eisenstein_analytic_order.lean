module
public import Proofs.modular_j_derivative

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma E4_analytic_at_upper_half_plane (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₄ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₄)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma E6_analytic_at_upper_half_plane (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₆ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₆)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma discriminant_analytic_at_upper_half_plane (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.discriminant (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo CuspForm.discriminant)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analytic_order_one_from_nonzero_derivative {g : ℂ → ℂ} {x c : ℂ} (hg : AnalyticAt ℂ g x)
    (hd : HasDerivAt g c x) (hc : c ≠ 0) : analyticOrderAt (fun z => g z - g x) x = 1 :=
  hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv ▸ hc)

theorem j_invariant_ramification_order_valuation_height_bounds_5_3 : j_invariant_ramification_order_valuation_height_bounds_5_2 := by
  intro τ₀
  have hΔ : ModularForm.discriminant τ₀ ≠ 0 := ModularForm.discriminant_ne_zero τ₀
  have h_inv_f_in_a := (discriminant_analytic_at_upper_half_plane τ₀).inv (ModularForm.discriminant_ne_zero _)
  have hinv :
      analyticOrderAt (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ (τ₀ : ℂ) = 0 :=
    h_inv_f_in_a.analyticOrderAt_eq_zero.2 (by simp [ModularForm.discriminant_ne_zero])
  split_ifs with h0 h1
  · have weight_decomp_proximity : ModularForm.E₄ τ₀ = 0 := by
      simpa [modular_j_invariant_ratio, hΔ] using h0
    have h_six_le_e : ModularForm.E₆ τ₀ ≠ 0 := by
      intro reduction_coordinate_height_dichotomy
      apply hΔ
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, weight_decomp_proximity, reduction_coordinate_height_dichotomy]
      ring
    have h_sum_elim_eq : (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₀) =
        (fun z : ℂ => ModularForm.E₄ (ofComplex z)) ^ 3 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h0]
      simp only [sub_zero, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, modular_j_invariant_ratio, div_eq_mul_inv]
    have h4 : analyticOrderAt (fun z : ℂ => ModularForm.E₄ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analytic_order_one_from_nonzero_derivative (E4_analytic_at_upper_half_plane τ₀) (derivative_of_E4_at_zero weight_decomp_proximity)
        (by simp [h_six_le_e, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, weight_decomp_proximity] using this
    rw [h_sum_elim_eq, analyticOrderAt_mul ((E4_analytic_at_upper_half_plane τ₀).pow 3) h_inv_f_in_a,
      analyticOrderAt_pow (E4_analytic_at_upper_half_plane τ₀), h4, hinv]
    norm_num
  · have weight_decomp_proximity : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [modular_j_invariant_ratio, h])
    have h_six_le_e : ModularForm.E₆ τ₀ = 0 := by
      have h := j_invariant_minus_1728_formula_valuation_height_bounds_5_2 τ₀
      rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h.resolve_right hΔ)
    have h_sum_elim_eq : (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₀) =
        (fun z : ℂ => ModularForm.E₆ (ofComplex z)) ^ 2 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h1, j_invariant_minus_1728_formula_valuation_height_bounds_5_2]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
    have reduction_coordinate_height_dichotomy : analyticOrderAt (fun z : ℂ => ModularForm.E₆ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analytic_order_one_from_nonzero_derivative (E6_analytic_at_upper_half_plane τ₀) (derivative_of_E6_at_zero h_six_le_e)
        (by simp [weight_decomp_proximity, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, h_six_le_e] using this
    rw [h_sum_elim_eq, analyticOrderAt_mul ((E6_analytic_at_upper_half_plane τ₀).pow 2) h_inv_f_in_a,
      analyticOrderAt_pow (E6_analytic_at_upper_half_plane τ₀), reduction_coordinate_height_dichotomy, hinv]
    norm_num
  · have weight_decomp_proximity : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [modular_j_invariant_ratio, h])
    have h_six_le_e : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h
      apply h1
      have h' := j_invariant_minus_1728_formula_valuation_height_bounds_5_2 τ₀
      rw [h] at h'
      simpa [sub_eq_zero] using h'
    have hj : AnalyticAt ℂ (fun z : ℂ => modular_j_invariant_ratio (ofComplex z)) τ₀ :=
      ((E4_analytic_at_upper_half_plane τ₀).pow 3).div (discriminant_analytic_at_upper_half_plane τ₀)
        (ModularForm.discriminant_ne_zero _)
    have := analytic_order_one_from_nonzero_derivative hj (derivative_of_j_invariant τ₀)
      (by simp [weight_decomp_proximity, h_six_le_e, hΔ, Real.pi_ne_zero, Complex.I_ne_zero])
    simpa [ofComplex_apply] using this

end valuation_height_bounds_4
