import Proofs.abelian_variety_heights_2
import Proofs.number_field_root_height
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.approximate_embedding
open NumberField bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

theorem degree_2 {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} {m : transcendence_basis_data_gaussian_theta_transformations L K g} {𝔞 : Set L'} {H H' : ℝ}
    (h : H ≤ H') : height_bound_condition_smooth_frame_approximation_height_bounds m 𝔞 H → height_bound_condition_smooth_frame_approximation_height_bounds m 𝔞 H' := fun ⟨I, a, b, c⟩ => ⟨I, a, b, c.trans h⟩

theorem predicate_monotone_in_height {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {m : transcendence_basis_data_gaussian_theta_transformations L K g} {H H' : ℝ}
    (h : H ≤ H') : height_bound_property_smooth_frame_approximation_height_bounds m H → height_bound_property_smooth_frame_approximation_height_bounds m H' := fun ⟨L₁, i, j, a, k⟩ => ⟨L₁, i, j, a, fun L' K' _ _ _ _ _ b hb => degree_2 h (k L' K' b hb)⟩

theorem height_conductor_bound_from_global_congruence (lb : height_to_conductor_bound) (d_tau_bound_inequality : valuation_independence_main_theorems.global_congruence_property) (span_2 : functoriality_adelic_ring) : height_monotonicity_condition := by
  intro K _ A H H'
  have main : ∀ {H H' : ℝ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))), 1 ≤ H → (∀ w ∉ S, A.galois_triviality_on_torsion w) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
      (∀ ω : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, ω.analytic_extension_into_cone → height_bound_property_smooth_frame_approximation_height_bounds ω H') → equiv_structure A H := fun S h1 h2 h3 h4 h5 =>
    ⟨h1, ⟨S, h2, h3⟩, fun ω hω => ⟨predicate_monotone_in_height h4 (h5 ω hω), lb _ _ _ ω _ (fun x hx => by
      obtain ⟨L, _, _, _, y, hy⟩ := exists_number_field_root_of_minpoly hx
      obtain ⟨A', ψ, c⟩ := span_2 K L (algebraMap K L) A
      exact implies_alg_closed ψ hx hy c.1 c.2.1) hω (predicate_monotone_in_height h4 (h5 ω hω)), fun 𝒩 h => (d_tau_bound_inequality K A ω 𝒩 hω h _).2 (predicate_monotone_in_height h4 (h5 ω hω))⟩⟩
  exact ⟨fun h ⟨h1, ⟨S, h2, h3⟩, h5⟩ => main S (h1.trans h) h2 (h3.trans h) h fun ω hω => (h5 ω hω).1, main⟩

end theta_abelian_variety_heights.P.approximate_embedding
