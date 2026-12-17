module
public import Proofs.theta_jacobian_derivatives

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

def nullstellensatz_degree_bound_gaussian_theta_transformations_2 : Prop :=
  ∀ g N : ℕ, 0 < N → 2 ∣ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ y : derivation_rank_kernel_structure g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (derivation_rank_kernel_structure g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (theta_function_gaussian_theta_transformations_3 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • theta_function_gaussian_theta_transformations_3 N τ z

theorem vanishing_implies_ideal_membership_gaussian_theta_transformations {g M : ℕ}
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

theorem degree_bound_implies_main (h_zero_locus_line : nullstellensatz_degree_bound_gaussian_theta_transformations_2) : polynomial_span_of_ideal_vanishing := by
  intro g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := h_zero_locus_line g M hM hdvd
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (vanishing_implies_ideal_membership_gaussian_theta_transformations hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [theta_function_gaussian_theta_transformations_3] using congrFun hz c

end bounded_height_framework_2.gaussian_theta_transformations
