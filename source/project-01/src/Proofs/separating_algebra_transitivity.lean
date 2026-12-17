import Proofs.derivation_approximation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.computable_field_resolution
open IntermediateField Set GT
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem adjoin_to_base_nonempty [Algebra k Ω] [Algebra k R] (h : torus_embedding_data k Ω) {S : Finset R} (ψ : Algebra.adjoin k (S : Set R) →ₐ[k] Ω) : Nonempty (Algebra.adjoin k (S : Set R) →ₐ[k] k) := by
  obtain ⟨T, e⟩ := ((Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset (R := k) S)).map ψ
  exact (h T).map fun χ => χ.comp (ψ.codRestrict _ fun x => e.ge ⟨x, trivial, rfl⟩)
theorem separating_algebra_pullback [Algebra k Ω] [Algebra k R] (j : R →ₐ[k] Ω) (h : torus_embedding_data k Ω) : torus_embedding_data k R := fun _ => adjoin_to_base_nonempty h (j.comp (Subalgebra.val _))
theorem separating_algebra_transitive [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (a : torus_embedding_data k Ω) (b : torus_embedding_data Ω R) : torus_embedding_data k R := fun S => by
  obtain ⟨φ⟩ := b S
  have m : ∀ x : Algebra.adjoin k (S : Set R), algebraMap _ R x ∈ Algebra.adjoin Ω (S : Set R) := fun x =>
    (Algebra.adjoin_le Algebra.subset_adjoin : Algebra.adjoin k (S : Set R) ≤ (Algebra.adjoin Ω (S : Set R)).restrictScalars k) x.2
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set R) →+* Algebra.adjoin Ω (S : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(algebraMap _ R).codRestrict _ m, fun c => Subtype.ext (IsScalarTower.algebraMap_apply k Ω R c)⟩
  exact adjoin_to_base_nonempty a ⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩
theorem separating_algebra_implies_bounded_degree_decomposition [Algebra Ω R] (h : torus_embedding_data Ω R) : algebraic_elements_in_bottom Ω R := fun a al => by
  obtain ⟨φ⟩ := h {a}
  obtain ⟨b, e⟩ : ∃ b : Algebra.adjoin Ω (({a} : Finset R) : Set R), (Subalgebra.val _) b = a := ⟨⟨a, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_singleton_self a))⟩, rfl⟩
  have z : Polynomial.aeval b (minpoly Ω a) = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply (Subalgebra.val _) b _).symm.trans ((congrArg (Polynomial.aeval · (minpoly Ω a)) e).trans (minpoly.aeval Ω a)))
  have r : (minpoly Ω a).IsRoot (φ b) := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, z, map_zero]
  exact mem_bot.2 (minpoly.mem_range_of_degree_eq_one Ω a (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible al.isIntegral) r))

theorem adjoin_algebraic_of_algebraically_independent (pow : steinberg_definition) (partial_sum_mul_element : intermediate_field_existence_for_large_n_derivation_approximation_framework) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (trace_ball : ∀ (W : Type) [Field W] [Algebra k W], transcendence_basis_derivation_property k W → torus_embedding_data k W → Algebra.IsAlgebraic k W) (a : torus_embedding_data k Ω) (b : torus_embedding_data Ω R) (g : transcendence_basis_derivation_property Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := partial_sum_mul_element k Ω R (separating_algebra_implies_bounded_degree_decomposition b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, inverse_and_lift_in_subring, al⟩ := h (n + 1) n.le_succ L ι p
  have w := trace_ball W inverse_and_lift_in_subring (separating_algebra_pullback W.val (separating_algebra_transitive a ((pow.2 Ω R g.1 (separating_algebra_implies_bounded_degree_decomposition b) L _ ι p).2.2.1 b)))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem algebraic_extension_composite (pow : derivation_approximation_framework.steinberg_definition) (partial_sum_mul_element : derivation_approximation_framework.intermediate_field_existence_for_large_n_derivation_approximation_framework) (trace_ball : derivation_approximation_framework.schanuel_style_algebraicity) : derivation_approximation_framework.triviality_of_intermediate_fields := by
  intro Ω R _ _ _ _ _ a b
  refine ⟨separating_algebra_implies_bounded_degree_decomposition b, fun C g => eq_bot_iff.2 fun x m => separating_algebra_implies_bounded_degree_decomposition b x (((adjoin_algebraic_of_algebraically_independent pow partial_sum_mul_element (fun W _ i => ?_) a (separating_algebra_pullback C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact trace_ball W
end derivation_approximation_framework.computable_field_resolution
