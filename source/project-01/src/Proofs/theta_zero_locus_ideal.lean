module
public import Proofs.theta_jacobian_derivatives

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private lemma eval_zero_implies_in_ideal {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ}
    (hG : ∀ z, eval (theta_function_gaussian_theta_transformations_3 M τ z) G = 0) :
    G ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M := by
  rw [extended_vanishing_ideal, RingHom.mem_ker]
  funext z
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) G
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ := by
    ext; rfl
  rw [hc] at h
  simpa [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval, theta_function_gaussian_theta_transformations_3, Function.comp_def] using
    h.trans (hG z)

theorem theta_zero_locus_implies_polynomial_span_gaussian_theta_transformations_2 : implication_theta_zero_locus_to_polynomial_span := by
  intro h_zero_locus_line g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := h_zero_locus_line g M (Nat.le_of_dvd hM hdvd)
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (eval_zero_implies_in_ideal hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [theta_function_gaussian_theta_transformations_3] using congrFun hz c

end bounded_height_framework_2.gaussian_theta_transformations
