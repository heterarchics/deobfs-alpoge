import Proofs.homogeneous_poly_bounds
import Proofs.schmidt_subspace_norm_bound

namespace multivariable_power_series_bounds

theorem System.system_value_analytic {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.weakly_holomorphic_modular_forms s i).choose_spec.1.system_value_analytic X.isOpen ξ hξ

theorem option_homogeneous_property_multivariable_power_series_bounds_3 : option_homogeneous_property_multivariable_power_series_bounds_2 := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.inverse_bounded X.system_value_analytic hf
  obtain ⟨G, h₁, h₂, h₃⟩ := homogeneous_vanishing_main_case_none (τ := Option σ) (E := ℂ × (σ → ℂ)) (by
    simp [add_comm])
    (r := complexity_bound_B B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.elim_2 X.system_value_analytic hy hf) (System.closure_none_nonzero_in_set X.system_value_analytic
      hf) hC
    (System.mv_poly_vanishing_on_dense_set X.system_value_analytic) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ :=
        homogeneous_system_vanishing_polynomial σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem height_inequality_bound_multivariable_power_series_bounds_3 : log_height_bound_property_multivariable_power_series_bounds := option_homogeneous_implies_log_height_bound option_homogeneous_property_multivariable_power_series_bounds_3

end multivariable_power_series_bounds
