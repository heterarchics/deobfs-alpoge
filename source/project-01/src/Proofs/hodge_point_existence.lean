import Proofs.periodic_approximation_splitting
import Proofs.structured_decomposition_exists

set_option autoImplicit false

theorem complex_torus_lattice.P.affine_transform : complex_torus_lattice.existence_of_Hodge_point := by
  intro K _ A _ σ
  refine ⟨?_, ?_, ?_⟩
  · let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic K abelian_variety_computability.algebraic_closure_Q_abelian_variety_classification :=
      ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩
    exact ⟨(IsAlgClosed.lift : abelian_variety_computability.algebraic_closure_Q_abelian_variety_classification →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  · obtain ⟨U, t, u, h⟩ := matrix_quadratic_forms_2.existence_of_structured_decomposition_matrix_quadratic_forms (complex_torus_lattice.to_algebra_object A) σ
    exact ⟨u.ker, u, U, t, rfl, h.1, h.2, h.3, h.4⟩
  · rintro e g Φ Λ ⟨F, hj, -, -⟩ ⟨u, U, t, rfl, h1, h2, h3, h4⟩
    have d := F.dim_eq
    subst d
    obtain ⟨P, b, -⟩ := complex_torus_lattice.P.periodic_approximation_and_congruence.extend_derivations_to_adjoin F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
    exact ⟨P, by rw [hj]; exact b⟩
