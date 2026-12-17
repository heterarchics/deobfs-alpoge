module
public import Proofs.valuation_extension_complex
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main bounded_height_framework_2.gaussian_theta_transformations.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.schmidt_subspace_valuation

private theorem is_algebraic_transfer_along_injective_ring_map {R S : Type*} [CommRing R] [CommRing S] [Algebra R ℂ]
    [Algebra S ℂ] (f : R →+* S) (hf : Function.Injective f)
    (hc : (algebraMap S ℂ).comp f = algebraMap R ℂ) {y : ℂ}
    (hy : IsAlgebraic R y) : IsAlgebraic S y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hpy

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem adjoin_ratios_in_field {J : Type} {t : J → ℂ} {y : ℂ} (h : y ∈ adjoin dual_algebraic_closure_Q (Set.range t)) :
    algebraic_over_adjoined t y :=
  isAlgebraic_algebraMap (R := adjoin dual_algebraic_closure_Q (Set.range t)) (⟨y, h⟩ : adjoin dual_algebraic_closure_Q (Set.range t))

theorem algebraic_dependence_transitivity {I J : Type} {v : I → ℂ} {t : J → ℂ} {y : ℂ}
    (h : ∀ i, v i ∈ adjoin dual_algebraic_closure_Q (Set.range t)) (hy : algebraic_over_adjoined v y) : algebraic_over_adjoined t y := by
  have hle : adjoin dual_algebraic_closure_Q (Set.range v) ≤ adjoin dual_algebraic_closure_Q (Set.range t) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr h)
  exact is_algebraic_transfer_along_injective_ring_map (IntermediateField.inclusion hle).toRingHom
    (IntermediateField.inclusion hle).toRingHom.injective (RingHom.ext fun _ => rfl) hy

theorem algebraic_dependence_subfield_closure {J : Type} {t : J → ℂ} {S : Set ℂ} (hS : ∀ y ∈ S, algebraic_over_adjoined t y) :
    ∀ y ∈ Subfield.closure S, algebraic_over_adjoined t y := by
  intro y hy
  have hle : Subfield.closure S ≤ (algebraicClosure (adjoin dual_algebraic_closure_Q (Set.range t)) ℂ).toSubfield :=
    Subfield.closure_le.mpr fun z hz => mem_algebraicClosure_iff.mpr (hS z hz)
  exact mem_algebraicClosure_iff.mp (hle hy)

theorem monic_polynomial_root_is_algebraically_dependent {G : ℕ} {u : Fin G → ℂ} {Φ : (MvPolynomial (Fin G) dual_algebraic_closure_Q)[X]}
    (hΦ : Φ.Monic) {y : ℂ}
    (hy : Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0) : algebraic_over_adjoined u y := by
  set A := adjoin dual_algebraic_closure_Q (Set.range u)
  let φ : MvPolynomial (Fin G) dual_algebraic_closure_Q →+* A :=
    (MvPolynomial.aeval fun i => (⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
  have hc : (algebraMap A ℂ).comp φ = (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ]
    · intro i
      simp [φ]
  refine ⟨Φ.map φ, (hΦ.map φ).ne_zero, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hy

private theorem adjoin_le_algebraic_closure {J : Type} {T : J → ℂ} {E : Subfield ℂ}
    (hT : ∀ j, T j ∈ E) :
    (adjoin dual_algebraic_closure_Q (Set.range T)).toSubfield ≤ (algebraicClosure E ℂ).toSubfield := by
  rw [adjoin_toSubfield, Subfield.closure_le]
  rintro z (⟨a, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    obtain ⟨p, hp, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    have hq : IsAlgebraic ℚ (algebraMap dual_algebraic_closure_Q ℂ a) := by
      refine ⟨p, hp, ?_⟩
      rw [aeval_def,
        ← RingHom.ext_rat ((algebraMap dual_algebraic_closure_Q ℂ).comp (algebraMap ℚ dual_algebraic_closure_Q)) (algebraMap ℚ ℂ),
        ← hom_eval₂, ← aeval_def, hpa, map_zero]
    exact is_algebraic_transfer_along_injective_ring_map (algebraMap ℚ E) (algebraMap ℚ E).injective
      (RingHom.ext_rat _ _) hq
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := E) (⟨T j, hT j⟩ : E)

theorem algebraic_dependence_implies_is_algebraic_algebraic_dependence_and_number_fields {J : Type} {T : J → ℂ} {E : Subfield ℂ} (hT : ∀ j, T j ∈ E) {y : ℂ}
    (hy : algebraic_over_adjoined T y) : IsAlgebraic E y := by
  have hle := adjoin_le_algebraic_closure hT
  let f : adjoin dual_algebraic_closure_Q (Set.range T) →+* algebraicClosure E ℂ :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC : IsAlgebraic (algebraicClosure E ℂ) y :=
    is_algebraic_transfer_along_injective_ring_map f f.injective (RingHom.ext fun _ => rfl) hy
  exact hC.restrictScalars E

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.schmidt_subspace_valuation
