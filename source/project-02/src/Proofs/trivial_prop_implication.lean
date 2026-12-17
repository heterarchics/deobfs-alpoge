import Proofs.modular_form_axioms

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry IntermediateField derivation_interpolation_data

open MvPolynomial in
theorem prop_implication_c_trivial : axioms_imply_automorphism_infinite_orbit := fun _ K _ _ _ k α h => by
  obtain ⟨s, hs, frame_derivative_formula⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {α})
    ((algebraicIndependent_singleton_iff (⟨α, rfl⟩ : ({α} : Set K))).2 h)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ frame_derivative_formula
  let τ (i : ℕ) : MvPolynomial s k ≃ₐ[k] MvPolynomial s k := .ofAlgHom (aeval fun j => .X j + i)
    (aeval fun j => .X j - i) (algHom_ext fun j => by simp) (algHom_ext fun j => by simp)
  let σ (i) := IsAlgClosure.equivOfEquiv K K ((frame_derivative_formula.1.aevalEquiv.symm.trans (τ i)).trans frame_derivative_formula.1.aevalEquiv).toRingEquiv
  have e (i p) : σ i (aeval (↑) p) = aeval (↑) (τ i p) := by
    rw [← frame_derivative_formula.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap, ← frame_derivative_formula.1.algebraMap_aevalEquiv]
    simp
  have e' (i) : σ i α = α + i := by simpa [τ] using e i (.X ⟨α, hs rfl⟩)
  exact ⟨σ, fun i l c => by simpa [e'] using c, fun i a ha =>
    show σ i (algebraMap k K ⟨a, ha⟩) = algebraMap k K ⟨a, ha⟩ by simpa [τ] using e i (C ⟨a, ha⟩)⟩

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
