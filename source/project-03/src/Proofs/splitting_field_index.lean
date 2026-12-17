import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace splitting_field_index

def splitting_field_index_type (F ι : Type) [Field F] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)] :
    Type := {i : ι // ∃ C : smooth_proper_integral_curve F, Nonempty (C.field ≃ₐ[F] K i)}

end splitting_field_index

theorem splitting_field_index : transition_matrix_implies_finite_classification := by
  intro hB F ι _ _ K _ _
  let A := splitting_field_index.splitting_field_index_type F ι K
  have : Finite A := Subtype.finite
  let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
  refine ⟨Nat.card A, fun j => Classical.choose (e.symm j).2, ?_, ?_⟩
  · exact Finite.card_subtype_le _
  · intro C' i ⟨f⟩
    let x : A := ⟨i, C', ⟨f⟩⟩
    refine ⟨e x, ?_⟩
    have hy : e.symm (e x) = x := e.symm_apply_apply x
    show C'.is_isomorphic (Classical.choose (e.symm (e x)).2)
    generalize e.symm (e x) = y at hy ⊢
    subst hy
    obtain ⟨g⟩ := Classical.choose_spec x.2
    exact (hB F C' _).2 ⟨f.trans g.symm⟩

end bounded_height_framework.smooth_proper_integral_curve
