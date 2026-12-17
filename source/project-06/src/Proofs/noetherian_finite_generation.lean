module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial

private theorem noetherian_finite_span {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set R) :=
  (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian _)

private theorem homogeneous_decomposition_finset {σ : Type*} {P : MvPolynomial σ ℤ → Prop}
    (T : Finset (MvPolynomial σ ℤ)) (hT : ∀ G ∈ T, ∃ e, G.IsHomogeneous e ∧ P G) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial σ ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, P (g j)) ∧ Set.range g = (T : Set _) := by
  refine ⟨T.card, fun j => (T.equivFin.symm j : MvPolynomial σ ℤ),
    fun j => Classical.choose (hT _ (T.equivFin.symm j).2),
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).1,
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).2, ?_⟩
  ext G
  constructor
  · rintro ⟨j, rfl⟩
    exact (T.equivFin.symm j).2
  · intro hG
    exact ⟨T.equivFin ⟨G, hG⟩, by simp⟩

theorem finite_generation_theta_polynomials_statement : finite_generation_theta_polynomials := by
  intro k _ _ V D θ
  obtain ⟨T, hTS, h_deformation⟩ := noetherian_finite_span
    {G : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ |
      ∃ e, G.IsHomogeneous e ∧ V.polynomial_local_integrality θ D G}
  obtain ⟨r, g, deg, hhom, h_homogeneous_in_set, hrange⟩ :=
    homogeneous_decomposition_finset (P := V.polynomial_local_integrality θ D) T fun G hG => hTS hG
  refine ⟨r, g, deg, hhom, h_homogeneous_in_set, fun G e hG boolean_component_weight => ?_⟩
  rw [hrange, ← h_deformation]
  exact Ideal.subset_span ⟨e, hG, boolean_component_weight⟩

end bounded_height_framework.V.extended_scheme_height_properties
