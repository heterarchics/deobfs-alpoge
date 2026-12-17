import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression

namespace invariant_function_structure
namespace Core
namespace cauchy_kernel_integral_bounds

open Complex Filter Topology Metric

theorem log_derivative_real_part_vanishes_on_critical_line (P : ℂ → ℂ) (hP : Differentiable ℂ P)
    (hsym : functional_equation_symmetry P) (t : ℝ) (ht : P ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0) :
    (logDeriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).re = 0 := by
  set g : ℝ → ℂ := fun σ => P ((σ : ℂ) + (t : ℂ) * I) with def_g_def
  have hg : ∀ σ : ℝ, HasDerivAt g (deriv P ((σ : ℂ) + (t : ℂ) * I)) σ := by
    intro σ
    have h1 : HasDerivAt (fun z : ℂ => P (z + (t : ℂ) * I)) (deriv P ((σ : ℂ) + (t : ℂ) * I))
        (σ : ℂ) := (hP _).hasDerivAt.comp_add_const (σ : ℂ) ((t : ℂ) * I)
    exact h1.comp_ofReal
  set φ : ℝ → ℝ := fun σ => ‖g σ‖ ^ 2 with phi_def_2
  have hφ : ∀ σ : ℝ, HasDerivAt φ (2 * inner ℝ (g σ) (deriv P ((σ : ℂ) + (t : ℂ) * I))) σ :=
    fun σ => (hg σ).norm_sq
  have phi_symmetry : (fun σ : ℝ => φ (1 - σ)) = φ := by
    funext σ
    simp only [phi_def_2, def_g_def]
    have e : ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I = 1 - (starRingEnd ℂ) ((σ : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e, hsym]
  have hA := (hφ (1 - 1 / 2)).comp_const_sub (1 : ℝ) (1 / 2)
  rw [phi_symmetry] at hA
  have hB := hφ (1 / 2)
  have huniq := hA.unique hB
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e2] at huniq
  have house_zero_eq_zero_house_function_and_theta_polynomials : inner ℝ (g (1 / 2)) (deriv P (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) = 0 := by
    linarith
  have hs : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  simp only [def_g_def, hs] at house_zero_eq_zero_house_function_and_theta_polynomials
  rw [Complex.inner] at house_zero_eq_zero_house_function_and_theta_polynomials
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at house_zero_eq_zero_house_function_and_theta_polynomials
  rw [logDeriv_apply, Complex.div_re, ← add_div]
  have hnum : (deriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).re * (P ((1 / 2 : ℂ) + (t : ℂ) * I)).re +
      (deriv P ((1 / 2 : ℂ) + (t : ℂ) * I)).im * (P ((1 / 2 : ℂ) + (t : ℂ) * I)).im = 0 := by
    linarith
  rw [hnum, zero_div]

end cauchy_kernel_integral_bounds
end Core
end invariant_function_structure
