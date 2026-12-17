import Proofs.homogeneous_cone_vanishing
import Proofs.scaled_eval_image_decomp
import Proofs.homogeneous_kernel_vanishing
import Proofs.schmidt_subspace_height_bound

namespace multivariable_power_series_bounds

theorem System.analytic_on_h_congruence {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.bounded_by_system_construction s i).choose_spec.1.analytic_on_h_congruence X.isOpen ξ hξ

theorem existence_of_homogeneous_polynomial_with_nonzero_constant_coefficient_multivariable_power_series_bounds_3 : existence_of_homogeneous_polynomial_with_nonzero_constant_coefficient_multivariable_power_series_bounds_2 := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.uniform_bound_exists_multivariable_power_series_bounds X.analytic_on_h_congruence hf
  obtain ⟨G, h₁, h₂, h₃⟩ := homogeneous_vanishing_on_cone_set (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := complexity_bound_B B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.exists_gaussian_embedding X.analytic_on_h_congruence hy hf) (System.closure_membership_nonzero_at_none X.analytic_on_h_congruence hf) hC
    (System.zero_set_closed_on_analytic_system X.analytic_on_h_congruence) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := existence_nonzero_homogeneous_vanishing_polynomial_multivariable_power_series_bounds σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem height_inequality_bound_multivariable_power_series_bounds_3 : height_inequality_bound_multivariable_power_series_bounds_2 := height_inequality_from_structural_conditions existence_of_homogeneous_polynomial_with_nonzero_constant_coefficient_multivariable_power_series_bounds_3

end multivariable_power_series_bounds
