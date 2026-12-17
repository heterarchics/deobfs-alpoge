module
public import Proofs.binary_form_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open NumberField Polynomial

theorem root_in_number_field_extension {F : Type} [Field F] [NumberField F] {f : F[X]}
    (hf : 0 < f.natDegree) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (ρ : L),
      aeval ρ f = 0 ∧ IntermediateField.adjoin F ({ρ} : Set L) = ⊤ ∧
        Module.finrank F L ≤ f.natDegree := by
  classical
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; simp at hf
  have hfu : ¬IsUnit f := fun h => by simp [natDegree_eq_zero_of_isUnit h] at hf
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hfu rational_in_zmultiples_implies_zero
  have : Fact (Irreducible g) := ⟨hg⟩
  have : Module.Finite F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : CharZero (AdjoinRoot g) :=
    charZero_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective
  have : FiniteDimensional ℚ (AdjoinRoot g) := Module.Finite.trans F (AdjoinRoot g)
  have : NumberField (AdjoinRoot g) := ⟨⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, inferInstance, AdjoinRoot.root g, ?_, ?_, ?_⟩
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hgf
  · exact IntermediateField.adjoin_root_eq_top g
  · rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_le_of_dvd hgf rational_in_zmultiples_implies_zero

end valuation_height_bounds_4
