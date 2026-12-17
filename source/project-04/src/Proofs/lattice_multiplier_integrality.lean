module
public import Proofs.nonsquare_quadratic_exists
public import Proofs.j_invariant_factorization
public import Proofs.period_pair_construction

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane

theorem lattice_multiplier_integrality {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n)
    (h : ∀ ω ∈ (period_pair_of_upper_half_plane τ μ hμ).lattice, α * ω ∈ (period_pair_of_upper_half_plane τ μ hμ).lattice) :
    IsIntegral ℤ (modular_j_invariant_ratio τ) := by
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp (h _ (period_pair_of_upper_half_plane τ μ hμ).ω₁_mem_lattice)
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.mp (h _ (period_pair_of_upper_half_plane τ μ hμ).ω₂_mem_lattice)
  simp only [period_pair_of_upper_half_plane] at hpq hrs
  have alpha_eq_pq : α = p + q * τ := mul_right_cancel₀ hμ (by linear_combination -hpq)
  have h_alpha_tau_eq : α * τ = r + s * τ := mul_left_cancel₀ hμ (by linear_combination -hrs)
  have hq : q ≠ 0 := by
    rintro rfl
    exact hα p (by simpa using alpha_eq_pq)
  have vec_dot_prop : (q : ℂ) * τ ^ 2 + (p - s) * τ - r = 0 := by
    rw [alpha_eq_pq] at h_alpha_tau_eq
    linear_combination h_alpha_tau_eq
  have hdisc : (p + s) ^ 2 < 4 * (p * s - q * r) := by
    have hy := τ.im_pos
    have hasFDeriv_re_of_hasDerivAt : (q : ℝ) * (τ.re * τ.re - τ.im * τ.im) + (p - s) * τ.re - r = 0 := by
      simpa [pow_two] using congrArg Complex.re vec_dot_prop
    have hasFDeriv_im_of_hasDerivAt : (q : ℝ) * (τ.re * τ.im + τ.im * τ.re) + (p - s) * τ.im = 0 := by
      simpa [pow_two] using congrArg Complex.im vec_dot_prop
    have hx : 2 * (q : ℝ) * τ.re + (p - s) = 0 := by
      have : τ.im * (2 * (q : ℝ) * τ.re + (p - s)) = 0 := by linear_combination hasFDeriv_im_of_hasDerivAt
      exact (mul_eq_zero.mp this).resolve_left hy.ne'
    have v_le_bound_expr : ((p : ℝ) - s) ^ 2 + 4 * q * r + 4 * (q * τ.im) ^ 2 = 0 := by
      linear_combination (-4 * (q : ℝ)) * hasFDeriv_re_of_hasDerivAt + (2 * (q : ℝ) * τ.re + (p - s)) * hx
    have hpos : 0 < ((q : ℝ) * τ.im) ^ 2 := by
      have : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      positivity
    have hR : ((p : ℝ) + s) ^ 2 < 4 * (p * s - q * r) := by nlinarith
    exact_mod_cast hR
  obtain ⟨n, hn⟩ := exists_nonsquare_quadratic hdisc
  refine fixed_point_integrality_valuation_height_bounds_5_3 !![s + n, r; q, p + n] ?_ τ ?_
  · rw [Matrix.det_fin_two_of]
    convert hn using 2
    ring
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_add]
    linear_combination -vec_dot_prop

end valuation_height_bounds_4
