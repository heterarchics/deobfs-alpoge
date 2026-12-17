module
public import Proofs.transcendence_setup
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.step_unconditional_bound_b
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup) {K₀ Ω : Type} [Field K₀] [Algebra S.E K₀] [Field Ω] [CharZero Ω] [Algebra K₀ Ω]
  [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]

abbrev algebra_map_sum_elim (ζ : Fin (S.r + 1) → K₀) (T : Finset (Fin (S.r + 1))) : Empty ⊕ T → Ω :=
  Sum.elim (fun i : Empty => algebraMap S.E Ω i.elim) fun t : T => algebraMap K₀ Ω (ζ t)

theorem algebraic_independence_preservation_bounded_dependence_auxiliary {g : ℕ} {ζ : Fin (S.r + 1) → K₀} {T : Finset (Fin (S.r + 1))}
    (hind : AlgebraicIndependent S.E fun t : T => ζ t) (hsize : ∀ l, bounded_dependence_with_constant g (fun t : T => ζ t) (ζ l)) :
    AlgebraicIndependent ℚ (algebra_map_sum_elim S (Ω := Ω) ζ T) ∧
      (∀ x : Ω, x ∈ (algebraMap S.E Ω).range ↔ IsAlgebraic (gen fun i : Empty => algebraMap S.E Ω i.elim) x) ∧
      ∀ l, bounded_dependence_with_constant g (algebra_map_sum_elim S (Ω := Ω) ζ T) (algebraMap K₀ Ω (ζ l)) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨?_, fun x => ?_, fun l => ?_⟩
  · have h1 : AlgebraicIndependent ℚ fun t : T => ζ t :=
      hind.restrictScalars (algebraMap ℚ S.E).injective
    have h2 := h1.map' (f := (algebraMap K₀ Ω).toRatAlgHom) (algebraMap K₀ Ω).injective
    have hinj : Function.Injective (Sum.elim (fun i : Empty => i.elim) id : Empty ⊕ T → T) := by
      rintro (⟨⟨⟩⟩ | a) (⟨⟨⟩⟩ | b) h
      exact congrArg Sum.inr h
    convert h2.comp _ hinj using 1
    funext s
    rcases s with ⟨⟨⟩⟩ | s
    rfl
  · have hbot : gen (fun i : Empty => algebraMap S.E Ω i.elim) = ⊥ := by
      simp [gen, Set.range_eq_empty]
    rw [hbot]
    haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ Ω) := Algebra.IsAlgebraic.of_finite ℚ _
    rw [← Algebra.IsAlgebraic.isAlgebraic_iff ℚ (⊥ : IntermediateField ℚ Ω)]
    constructor
    · rintro ⟨e, rfl⟩
      have he : IsAlgebraic ℚ e := by
        haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
        haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
        exact Algebra.IsAlgebraic.isAlgebraic e
      exact he.algebraMap
    · intro hx
      have hxE : IsIntegral S.E x := (hx.isIntegral).tower_top
      haveI : Algebra.IsIntegral S.E (Algebra.adjoin S.E {x}) :=
        Algebra.IsIntegral.adjoin fun y hy => (Set.mem_singleton_iff.1 hy) ▸ hxE
      obtain ⟨e, he⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := S.E)
        (K := Algebra.adjoin S.E {x})).2 ⟨x, Algebra.subset_adjoin rfl⟩
      exact ⟨e, congrArg Subtype.val he⟩
  · obtain ⟨H, hH, hb, hz⟩ := hsize l
    have hinj : Function.Injective (Option.map (Sum.inr : T → Empty ⊕ T)) := Option.map_injective Sum.inr_injective
    refine ⟨rename (Option.map Sum.inr) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
      (bounded_poly_closure_properties_holds _ (Option (Empty ⊕ T)) g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    have : ((fun o : Option (Empty ⊕ T) => o.elim (algebraMap K₀ Ω (ζ l)) (algebra_map_sum_elim S ζ T)) ∘
        Option.map Sum.inr) = algebraMap K₀ Ω ∘ fun o : Option T => o.elim (ζ l) fun t => ζ t := by
      funext o; rcases o with _ | o <;> rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem empty_index_transitivity {F : Type} [CommRing F] {e : ℕ} {x : F}
    (h : bounded_dependence_with_constant e (fun i : Empty => i.elim) x) : bounded_algebraic_dependence e fun _ : Unit => x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Option Empty => ()) := by
    rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) -; rfl
  refine ⟨rename (fun _ => ()) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
    (bounded_poly_closure_properties_holds _ Unit e e H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  rw [aeval_rename]
  convert hz using 3
  funext o; rcases o with _ | ⟨⟨⟩⟩; rfl

end valuation_height_bounds_3.derivation_height_main.step_unconditional_bound_b
