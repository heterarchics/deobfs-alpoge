import Proofs.valuation_ring_axiom_levels

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_restriction_approximation_transfer
open valuation_derivation_degree.V Polynomial TensorProduct smooth_proper_integral_curve
open scoped Classical

variable {E E' M M' : Type} [Field E] [Field E'] [Field M] [Field M'] [Algebra E M] [Algebra E' M']
  (e : E ≃+* E') (e' : M ≃+* M') (h : ∀ a, e' (algebraMap E M a) = algebraMap E' M' (e a))

theorem valuation_lt_one_iff_comap (O : ValuationSubring M') (y : M) :
    (O.comap e'.toRingHom).valuation y < 1 ↔ O.valuation (e' y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or]
  simp

theorem val_one_eq (O : ValuationSubring M') (y : M) (hy : O.valuation (e' y) = 1) :
    (O.comap e'.toRingHom).valuation y = 1 :=
  le_antisymm (((O.comap e'.toRingHom).valuation_le_one_iff y).2 ((O.valuation_le_one_iff (e' y)).1 hy.le))
    (not_lt.1 fun a => ((valuation_lt_one_iff_comap e' O y).1 a).ne hy)

include h

theorem symm_algebraMap_commute (a : E') : e'.symm (algebraMap E' M' a) = algebraMap E M (e.symm a) := by
  rw [e'.symm_apply_eq, h, e.apply_symm_apply]

theorem gen_mem_preserved {s : Set M} {t : Set M'} (hs : ∀ y ∈ s, e' y ∈ t) {y : M} (hy : y ∈ gen (⊤ : Subring E) s) :
    e' y ∈ gen (⊤ : Subring E') t :=
  (gen_le_iff (C := (gen (⊤ : Subring E') t).comap e'.toRingHom)).2
    ⟨fun a _ => show e' _ ∈ gen ⊤ t from h a ▸ algebra_map_mem_gen (Subring.mem_top _), fun y a => mem_gen_of_mem_set (hs y a)⟩ hy

theorem integral_closure_mem_preserved {φ y : M} (hy : y ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring E) φ) : e' y ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring E') (e' φ) :=
  IsIntegral.map_of_comp_eq (R := gen (⊤ : Subring E) {φ}) (T := gen (⊤ : Subring E') {e' φ})
    (e'.toRingHom.restrict _ _ fun _ a => gen_mem_preserved e e' h (by simp) a) e'.toRingHom rfl hy

def restriction_of_valuation_subring (P : place_type_measure_minkowski_constructions E M) : place_type_measure_minkowski_constructions E' M' := ⟨P.1.comap e'.symm.toRingHom, P.2.1.comp e'.symm.surjective, fun a a0 =>
  (congrArg P.1 (symm_algebraMap_commute e e' h a)).trans (P.2.2 _ (by simpa using a0))⟩

theorem restriction_eval_on_image (P : place_type_measure_minkowski_constructions E M) (y : M) : (restriction_of_valuation_subring e e' h P).1 (e' y) = P.1 y := congrArg P.1 (e'.symm_apply_apply y)

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m} {R : Subring K} {Q : Fin m → place_type_measure_minkowski_constructions K L}

theorem map_3 {P : Set (ValuationSubring M)} {P' : Set (ValuationSubring M')} (Φ : pullback_context Δ R Q E P)
    (hP : ∀ O, O ∈ P' ↔ O.comap e'.toRingHom ∈ P) : Nonempty (pullback_context Δ R Q E' P') := by
  have hφ : ∀ b : Bool, e' (if b then Φ.x⁻¹ else Φ.x) = if b then (e' Φ.x)⁻¹ else e' Φ.x := fun b => by
    cases b <;> simp
  refine ⟨⟨e.toRingHom.comp Φ.ψ, fun b => e'.toRingHom.comp (Φ.χ b), e' Φ.x, fun a => Φ.tr ?_, fun b a => ?_,
    fun y y' n a => ?_, fun b => ?_, fun b => ?_, fun b c hc u a O hu ha hO hx frame_derivative_formula => ?_⟩⟩
  · exact (isAlgebraic_ringHom_iff_of_comp_eq e e'.toRingHom e'.injective (RingHom.ext fun a => (h a).symm)).1 a
  · simp [Φ.const, h]
  · simp [Φ.overlap y y' n a]
  · ext y
    obtain ⟨y, rfl⟩ := e'.surjective y
    rw [← hφ]
    refine ⟨fun a => integral_closure_mem_preserved e e' h ?_, fun a => gen_mem_preserved e e' h (s := Set.range (Φ.χ b)) (by simp) ?_⟩
    · rw [← Φ.range]
      simpa using gen_mem_preserved e.symm e'.symm (symm_algebraMap_commute e e' h) (t := Set.range (Φ.χ b))
        (by rintro _ ⟨z, rfl⟩; exact ⟨z, (e'.symm_apply_apply _).symm⟩) a
    · rw [Φ.range]
      simpa using integral_closure_mem_preserved e.symm e'.symm (symm_algebraMap_commute e e' h) a
  · intro Λ hΛ
    let := Φ.ψ.toAlgebra
    let := (e.toRingHom.comp Φ.ψ).toAlgebra
    let τ := Algebra.TensorProduct.congr (R := R) (S := R) ({ e with commutes' := fun _ => rfl } : E ≃ₐ[R] E')
      (AlgEquiv.refl (R := R) (A₁ := Δ.ring R b))
    have := Φ.inj b ((e'.symm.toRingHom.comp Λ).comp τ.toRingEquiv.toRingHom) fun a y => by
      change e'.symm (Λ (e a ⊗ₜ y)) = _
      rw [hΛ, map_mul, symm_algebraMap_commute e e' h]; simp
    exact Function.Injective.of_comp_right (Function.Injective.of_comp (f := e'.symm) this) τ.surjective
  · rw [hP, ← Φ.marks b c hc u a _ hu ha (fun a => show e' _ ∈ O from h a ▸ hO _) (show e' _ ∈ O from hφ b ▸ hx)
      (val_one_eq e' O _ frame_derivative_formula), valuation_lt_one_iff_comap]
    rfl

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_restriction_approximation_transfer
