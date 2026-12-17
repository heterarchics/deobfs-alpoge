module

public import Proofs.spectral_character_approx_2

@[expose] public section

namespace spectral_character_approximation.galois_compositum_lift

open NumberField IntermediateField

theorem exists_galois_compositum (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra L M)
      (_ : IsScalarTower K L M) (_ : IsGalois ℚ M), IsGalois K M := by
  let A := AlgebraicClosure L
  haveI : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ L A
  haveI : IsAlgClosure ℚ A := ⟨inferInstance, inferInstance⟩
  haveI : Normal ℚ A := IsAlgClosure.normal ℚ A
  let M := normalClosure ℚ L A
  haveI hfin : FiniteDimensional ℚ M := inferInstance
  haveI hnorm : Normal ℚ M := inferInstance
  haveI h_extra_35 : IsGalois ℚ M := ⟨⟩
  letI algebraic_element_from_dependence : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  haveI tow : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI bounded_integer_matrix_span : NumberField M := ⟨⟩
  refine ⟨M, inferInstance, bounded_integer_matrix_span, algebraic_element_from_dependence, inferInstance, tow, ?_, ?_⟩
  · convert h_extra_35
  · exact IsGalois.tower_top_of_isGalois ℚ K M

end spectral_character_approximation.galois_compositum_lift
