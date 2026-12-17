import Proofs.derivation_approximation
import Proofs.nonsingular_det_factorization
set_option autoImplicit false

namespace derivation_approximation_framework.wronskian_derivation_frames

theorem implies_valuation_derivation_transfer_3 (power_2 : derivation_approximation_framework.steinberg_definition) : derivation_approximation_framework.matrix_rank_condition := by
  intro k Ω R _ _ _ _ _ _ _ _ fg property_transfer_to_module r ψ spanning_set_from_cardinality_bound_main Λ _ L _ _ _ _ ι hp
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have li := (power_2.2 Ω R fg property_transfer_to_module L (Λ × Fin r) ι hp).2.2.2.2.1 _ ψ spanning_set_from_cardinality_bound_main.2.1
  have ne := matrix_determinant_factorization.determinant_nonzero_matrix_determinant_factorization (fun z b => ι z (ψ b)) ⟨0, spanning_set_from_cardinality_bound_main.1⟩ li
  have hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, matrix_determinant_factorization.make_tuple (fun z b => ι z (ψ b)) fun a => π (l, a)) /
      (∏ l, matrix_determinant_factorization.make_tuple (fun z b => ι z (ψ b)) fun a => (l, a)) ∈ (Φ k ψ ι).toSubfield := fun π =>
    IntermediateField.subset_adjoin k _ ⟨π, rfl⟩
  refine ⟨matrix_determinant_factorization.product_determinants_nonzero ne (fun x => x) Function.injective_id _, fun Λ' _ e => IntermediateField.adjoin_le_iff.2 ?_, fun four_element_fin_vector e =>
    matrix_determinant_factorization.extend_derivations_to_adjoin ⟨0, spanning_set_from_cardinality_bound_main.1⟩ ne hF four_element_fin_vector e (⨆ i, (ι (e i)).fieldRange).toSubfield fun i b =>
      le_iSup (fun i => (ι (e i)).fieldRange) i ⟨ψ b, rfl⟩⟩
  rintro _ ⟨π, rfl⟩
  exact matrix_determinant_factorization.sub_2 ⟨0, spanning_set_from_cardinality_bound_main.1⟩ ne hF e e.injective π

end derivation_approximation_framework.wronskian_derivation_frames
