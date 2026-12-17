module
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.integral_over_ideal
open MvPolynomial

theorem mv_polynomial_ring_hom_ext_polynomial_eliminability_2 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def mv_polynomial_curry_eval (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem curry_eval_compatibility {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x f = (mv_polynomial_curry_eval γ ι f).eval₂ (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : ring_hom_from_pq c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (mv_polynomial_curry_eval γ ι).toRingHom := by
    apply mv_polynomial_ring_hom_ext_polynomial_eliminability_2
    intro i
    cases i <;> simp [ring_hom_from_pq, mv_polynomial_curry_eval]
  exact RingHom.congr_fun h f

theorem ideal_preservation_property_holds : ideal_preservation_property := by
  unfold ideal_preservation_property
  intro K _ _ κ γ ι c x hc hx S _ c' x' h_t_mem_invariant f hf
  set F := mv_polynomial_curry_eval γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply mv_polynomial_ring_hom_ext_polynomial_eliminability_2
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← curry_eval_compatibility]
    exact hf
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [curry_eval_compatibility, eval₂_eq_eval_map, ← hF]
  have house_zero_eq_zero_house_function_and_theta_polynomials : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using h_t_mem_invariant _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]

end bounded_height_framework_2.V.integral_over_ideal
