module
public import Proofs.gaussian_theta_fderiv

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry Filter Topology Module

private theorem strict_deriv_separation_gives_linear_equiv {g : ℕ} {ι : Type*}
    (f : ι → (Fin g → ℂ) → ℂ) (z₀ : Fin g → ℂ)
    (hstrict : ∀ s, HasStrictFDerivAt (f s) (fderiv ℂ (f s) z₀) z₀)
    (hsep : ∀ v : Fin g → ℂ, v ≠ 0 → ∃ s, fderiv ℂ (f s) z₀ v ≠ 0) :
    ∃ (s : Fin g → ι) (L : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)),
      HasStrictFDerivAt (fun z i => f (s i) z) (L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) z₀ := by
  let D : ι → Dual ℂ (Fin g → ℂ) := fun s => (fderiv ℂ (f s) z₀ : (Fin g → ℂ) →ₗ[ℂ] ℂ)
  have h_deformation : Submodule.span ℂ (Set.range D) = ⊤ :=
    Submodule.span_eq_top_of_ne_zero fun z hz => by
      obtain ⟨s, hs⟩ := hsep z hz
      exact ⟨D s, ⟨s, rfl⟩, hs⟩
  obtain ⟨b, h_lin_indep_4, h_li, lin_indep_witness⟩ := exists_linearIndependent ℂ (Set.range D)
  let B : Basis b ℂ (Dual ℂ (Fin g → ℂ)) :=
    Basis.mk lin_indep_witness (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, h_li, h_deformation])
  let e : Fin g ≃ b := ((Pi.basisFun ℂ (Fin g)).dualBasis).indexEquiv B
  have hex : ∀ i, ∃ s, D s = (e i : Dual ℂ (Fin g → ℂ)) := fun i => h_lin_indep_4 (e i).2
  choose s hs using hex
  let linear_map_pi : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) := LinearMap.pi fun i => D (s i)
  have hinj : Function.Injective linear_map_pi := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have hb : ∀ φ ∈ b, φ z = 0 := by
      intro φ hφ
      obtain ⟨i, hi⟩ := e.surjective ⟨φ, hφ⟩
      have := congrFun hz i
      simp only [linear_map_pi, LinearMap.pi_apply, Pi.zero_apply, hs] at this
      rw [hi] at this
      exact this
    have cubic_diophantine_bound_for_helper_fn : ∀ φ : Dual ℂ (Fin g → ℂ), φ z = 0 := by
      intro φ
      have hle : Submodule.span ℂ b ≤ LinearMap.ker (Dual.eval ℂ (Fin g → ℂ) z) :=
        Submodule.span_le.2 fun φ hφ => by simpa using hb φ hφ
      rw [h_li, h_deformation] at hle
      simpa using hle (Submodule.mem_top (x := φ))
    exact (Submodule.mem_bot ℂ).2 ((forall_dual_apply_eq_zero_iff ℂ z).1 cubic_diophantine_bound_for_helper_fn)
  refine ⟨s, (LinearEquiv.ofInjectiveEndo linear_map_pi hinj).toContinuousLinearEquiv, ?_⟩
  rw [hasStrictFDerivAt_pi']
  intro i
  convert hstrict (s i) using 1
  ext x
  simp [linear_map_pi, D]

theorem main_implication_chain_holds_gaussian_theta_transformations : main_implication_chain_gaussian_theta_transformations_11 := by
  intro hA hB F _ A σ U t u N M hM hu hN W hW applied z₀ hz
  let G : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hG : ∀ z, G z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [G, Matrix.toLin'_apply, Matrix.mulVec_smul]
  refine strict_deriv_separation_gives_linear_equiv _ z₀ (fun s => ?_)
    (hB F A σ U t u N M hM hu hN W hW applied z₀ hz)
  obtain ⟨hO, hd⟩ := hu.complex_analytic_subalgebra_discriminant_fiber_algebra W s
  have hcomp : (fun z => geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W s)
      = (fun w => geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (u w)).left W s) ∘ G := by
    funext z
    simp only [Function.comp_apply, hG, geometrically_integral_proper_over_spec.scaled_period_map]
  have hz₀ : z₀ ∈ G ⁻¹' {w | ⊤ ≤ (Additive.toMul (u w)).left ⁻¹ᵁ W} := by
    have := hz.self_of_nhds
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hG, geometrically_integral_proper_over_spec.scaled_period_map] using this
  rw [hcomp]
  exact hA _ _ _ z₀ (hO.preimage G.continuous) hz₀
    (hd.comp G.differentiableOn fun z hz => hz)

end bounded_height_framework.gaussian_theta_transformations
