import Proofs.bounded_height_framework_2
import Proofs.polynomial_growth_bounds

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial bounded_height_framework_2 bounded_height_framework_2.main_multivariable_approximation

theorem prime_ideal_division_from_analytic_data : covering_space_lift_exists → polynomial_divisibility_property_main_multivariable_approximation → prime_ideal_division_property := by
  intro val_compatibility poly_grade N P u y B k pr h_gaussian_step c_prime_is_valid subring_of_pairs
  obtain ⟨K, _, _, π, scalar_mul_filtration_step, fr⟩ := growth_bounds_and_analytic_tools.field P pr
  obtain ⟨n, ξ, h_cross_ratio⟩ := growth_bounds_and_analytic_tools.integrality_gluing fr
  obtain ⟨x, x0, x1, C0prime_lower_bound⟩ := growth_bounds_and_analytic_tools.make_instance fr
  obtain ⟨t, Δ, Z, ⟨hd, ⟨Q, hQ, -, adjugate_times_eval⟩, -⟩, hS⟩ := val_compatibility ℂ K (Option (Fin N)) n ξ (fun o => o.elim (π u)⁻¹ fun i => π (X i))
    ⟨⟨N, x, x0, x1, C0prime_lower_bound⟩⟩ h_cross_ratio
  choose S hS using hS
  have hd' : Δ = Z.field_sum_sq_bound := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _))).symm
  subst hd' hQ'
  obtain ⟨h, h1, h2, h3⟩ := growth_bounds_and_analytic_tools.index_type_constructor fr (W := Z.matrix_factorization_consequence) (Ω := {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0}) Z.monic ((map_ne_zero_iff _ h_cross_ratio.1).2 Z.period_pair_discriminant_nonzero) adjugate_times_eval
    (fun z => h_gaussian_step ((scalar_mul_filtration_step u).1 z)) (fun i => hS (some i)) (hS none) (fun _ => Iff.rfl) (fun x a b => ⟨fun f m => a f ((scalar_mul_filtration_step f).2 m), b⟩) c_prime_is_valid
    fun x m => subring_of_pairs x m.1 m.2
  obtain ⟨e, he⟩ := poly_grade n Z
  obtain ⟨F, -, hF⟩ := he h (fun U σ s => h1 U σ s.2.1 s.2.2) h2
  obtain ⟨f, g, g_at_base, H⟩ := h3 F e hF
  exact ⟨f, g, fun m => g_at_base ((scalar_mul_filtration_step g).2 m), fun z hz => H z fun f a => hz f ((scalar_mul_filtration_step f).1 a)⟩

end ideal_saturation_main_theorems
