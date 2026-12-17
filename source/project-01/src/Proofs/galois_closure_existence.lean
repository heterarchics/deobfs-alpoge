module
public import Proofs.nonarchimedean_height_det

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open IntermediateField

theorem galois_closure_existence_result : galois_closure_existence := by
  intro F _ _ d hd
  have : Nonempty (F →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
  let K := normalClosure ℚ F (AlgebraicClosure ℚ)
  have : NumberField K := ⟨⟩
  have hc : Fintype.card (F →ₐ[ℚ] K) = d :=
    hd ▸ AlgHom.card_of_splits ℚ F K IsNormalClosure.splits
  exact ⟨K, inferInstance, inferInstance, inferInstance, ⟨(Fintype.equivFinOfCardEq hc).symm⟩⟩

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
