module
public import Proofs.theta_function_analyticity

public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

private theorem analytic_eval2_mvpolynomial {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (hf : ∀ c, AnalyticOnNhd ℂ (f c) Set.univ)
    (Q : MvPolynomial σ L) :
    AnalyticOnNhd ℂ (fun z => eval₂ i (fun c => f c z) Q) Set.univ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq =>
    simp only [eval₂_add]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p n hp =>
    simp only [eval₂_mul, eval₂_X]
    exact fun z hz => (hp z hz).mul (hf n z hz)

private theorem eval2_hom_composition_gaussian_theta_transformations_2 {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (Q : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q z = eval₂ i (fun c => f c z) Q :=
  eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q

theorem lindemann_weierstrass_zero_set_and_aeval : ax_lindemann_weierstrass_imp_zero_set_and_aeval := by
  intro hAn h_zero_monomial g M τ hτ L _ i Q hQ
  have h_analytic_eval_2 := analytic_eval2_mvpolynomial i (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)
    (fun c => hAn g M τ hτ c) Q
  have kernel_nonzero : ∃ z, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hQ
    rw [extended_vanishing_ideal, RingHom.mem_ker]
    funext z
    rw [eval2_hom_composition_gaussian_theta_transformations_2]
    exact hcon z
  have house_zero_eq_zero_house_function_and_theta_polynomials := h_zero_monomial g _ h_analytic_eval_2 kernel_nonzero
  rw [ae_iff]
  simpa using house_zero_eq_zero_house_function_and_theta_polynomials

end bounded_height_framework_2.gaussian_theta_transformations
