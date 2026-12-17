module
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial Filter Topology

private theorem eval_mv_poly_analytic_gaussian_theta_transformations {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (boolean_component_weight : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) (P : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v P)
      Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    exact analyticOnNhd_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (boolean_component_weight c)

private theorem eval_mv_poly_kernel_is_prime {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (boolean_component_weight : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) :
    (RingHom.ker (MvPolynomial.eval₂Hom
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v)).IsPrime := by
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v
  refine (Ideal.isPrime_iff).2 ⟨RingHom.ker_ne_top φ, ?_⟩
  intro P Q hPQ
  rw [RingHom.mem_ker, map_mul] at hPQ
  by_contra kernel_nonzero
  rw [not_or, RingHom.mem_ker, RingHom.mem_ker] at kernel_nonzero
  obtain ⟨hP, hQ⟩ := kernel_nonzero
  obtain ⟨z₁, hz₁⟩ : ∃ z, φ P z ≠ 0 := Function.ne_iff.1 hP
  have h_sigma_3 := eval_mv_poly_analytic_gaussian_theta_transformations v boolean_component_weight P
  have h_aeval_eq_11 := eval_mv_poly_analytic_gaussian_theta_transformations v boolean_component_weight Q
  have box_extension_bound : ∀ᶠ z in 𝓝 z₁, φ P z ≠ 0 :=
    (h_sigma_3 z₁ (Set.mem_univ _)).continuousAt.eventually_ne hz₁
  have h_eval_vanishes_near : φ Q =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [box_extension_bound] with z hz
    have h0 : φ P z * φ Q z = 0 := congrFun hPQ z
    exact (mul_eq_zero.1 h0).resolve_left hz
  have cubic_diophantine_bound_for_helper_fn := h_aeval_eq_11.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁) h_eval_vanishes_near
  exact hQ (funext fun z => cubic_diophantine_bound_for_helper_fn (Set.mem_univ z))

theorem analyticity_implies_prime_ideal : implies_prime_ideal := by
  intro hθ g M τ σ ε hτ
  refine eval_mv_poly_kernel_is_prime _ fun c => ?_
  exact (analyticOnNhd_const.mul (hθ g M τ hτ (σ c)))

end bounded_height_framework.gaussian_theta_transformations
