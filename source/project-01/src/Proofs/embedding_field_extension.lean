import Proofs.height_proportionality_relation

namespace matrix_quadratic_forms_2.height_approximation_main.period_domain_height_bound

open galois_stabilizer_spec

theorem galois_embedding_transitivity {F : Type} [Field F] [NumberField F] (ψ : F →+* ℂ) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) :
    ∃ φ : F →+* algebraic_closure_Q_galois_stabilizer_arithmetic, e.comp φ = ψ := by
  let : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := e.toAlgebra
  have hmem : ∀ x : F, ψ x ∈ e.range := by
    intro x
    have hx : IsIntegral ℚ (ψ x) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) x).map ψ.toRatAlgHom
    have hx' : IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic (ψ x) := hx.tower_top
    exact minpoly.mem_range_of_degree_eq_one algebraic_closure_Q_galois_stabilizer_arithmetic (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible algebraic_closure_Q_galois_stabilizer_arithmetic (minpoly.irreducible hx'))
  let σ : algebraic_closure_Q_galois_stabilizer_arithmetic ≃+* e.range :=
    RingEquiv.ofBijective e.rangeRestrict
      ⟨fun a b h => e.injective (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  refine ⟨σ.symm.toRingHom.comp (ψ.codRestrict e.range hmem), ?_⟩
  ext x
  exact congrArg Subtype.val (σ.apply_symm_apply ⟨ψ x, hmem x⟩)

end matrix_quadratic_forms_2.height_approximation_main.period_domain_height_bound
