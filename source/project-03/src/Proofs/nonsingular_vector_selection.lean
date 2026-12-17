module
public import Proofs.artin_schreier_lifting

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

theorem independent_vectors_nonsingular_selection_applied : independent_vectors_nonsingular_selection := by
  intro S κ L _ _ _ _ v boolean_component_weight
  set A : Matrix L κ S := Matrix.of fun l j => v j l
  have hcol : LinearIndependent S A.col := boolean_component_weight
  have h_deformation : Submodule.span S (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Module.finrank_fintype_fun_eq_card]
  obtain ⟨ι, a, ha, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' S A.row
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  let b : Module.Basis ι S (κ → S) := Module.Basis.mk hli (by rw [homogeneous_submodule_as_span, h_deformation])
  let e : κ ≃ ι := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_fintype_fun_eq_card (R := S), Module.finrank_eq_card_basis b]
  refine ⟨a ∘ e, (Matrix.isUnit_iff_isUnit_det _).mp ?_ |>.ne_zero⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective)

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
