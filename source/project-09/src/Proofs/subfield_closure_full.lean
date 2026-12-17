module
public import Proofs.alg_indep_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open bounded_height_framework.V bounded_height_framework.V.height_bound_framework_2

theorem subfield_closure_is_full_field : subfield_closure_full := by
  intro X g hX
  let F : IntermediateField ℚ X.K :=
    (Subfield.closure (X.z.A : Set X.K)).toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    apply Subfield.subset_closure
    rcases i with k | l
    · exact X.mem.1 k
    · exact X.mem.2.1 l
  have htop : IntermediateField.adjoin ℚ (Set.range (Sum.elim X.c X.w)) = ⊤ := bounded_height_framework.V.algebraic_independence_bounding.Field.field_extension_data.top hX
  rw [htop] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField ℚ X.K))

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
