import Proofs.shifted_eval_analytic_germ
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_adjoint_and_bilinear_forms.ideal_saturation_main_theorems
open Filter Topology MvPolynomial
variable {n : ℕ} {K : Subfield ℂ} {a : Fin n → ℂ}

theorem dependent_element_satisfies_polynomial_analytic_germ_polynomial_evaluation (hind : AlgebraicIndependent K a) {κ : Type} (x : κ → ℂ)
    (hmax : ∀ k, ¬ AlgebraicIndependent K fun o : Option (Fin n) => o.elim (x k) a) :
    ∀ k, ∃ P : Polynomial (period_domain_seminorm_axiom_bundle n K), P ≠ 0 ∧ P.eval₂ (min_gap_nnreal hind) (x k) = 0 := by
  intro k
  have h1 : ¬ Transcendental (Algebra.adjoin K (Set.range a)) (x k) := fun ht =>
    hmax k (AlgebraicIndependent.option_iff.2 ⟨hind, ht⟩)
  obtain ⟨P, hP, hPe⟩ := not_not.1 h1
  let phi_is_nonzero : Algebra.adjoin K (Set.range a) →+* period_domain_seminorm_axiom_bundle n K :=
    (algebraMap (MvPolynomial (Fin n) K) (period_domain_seminorm_axiom_bundle n K)).comp hind.aevalEquiv.symm.toRingEquiv.toRingHom
  have phi_bound : Function.Injective phi_is_nonzero :=
    (IsFractionRing.injective (MvPolynomial (Fin n) K) (period_domain_seminorm_axiom_bundle n K)).comp hind.aevalEquiv.symm.injective
  have hcomp : (min_gap_nnreal hind).comp phi_is_nonzero = (Algebra.adjoin K (Set.range a)).val.toRingHom := by
    refine RingHom.ext fun s => ?_
    show min_gap_nnreal hind (algebraMap _ _ (hind.aevalEquiv.symm s)) = (s : ℂ)
    rw [ring_hom_to_complex_eq_aeval, ← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨P.map phi_is_nonzero, (Polynomial.map_ne_zero_iff phi_bound).2 hP, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  rw [Polynomial.aeval_def] at hPe
  exact hPe

end theta_series_lie_algebra.lie_adjoint_and_bilinear_forms.ideal_saturation_main_theorems
