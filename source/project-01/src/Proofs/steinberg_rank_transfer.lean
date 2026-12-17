import Proofs.derivation_approximation
import Proofs.nonsingular_det_factorization
set_option autoImplicit false

namespace derivation_approximation_framework.wronskian_derivation_frames

theorem implies_valuation_derivation_transfer_3 (power_sum_product_bound : derivation_approximation_framework.steinberg_definition) : derivation_approximation_framework.matrix_rank_condition := by
  intro k Ω R _ _ _ _ _ _ _ _ fg holds_commutation_under_algebra_map r ψ rational_point_extension Λ _ L _ _ _ _ ι hp
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have li := (power_sum_product_bound.2 Ω R fg holds_commutation_under_algebra_map L (Λ × Fin r) ι hp).2.2.2.2.1 _ ψ rational_point_extension.2.1
  have ne := matrix_determinant_factorization.determinant_nonzero_matrix_determinant_factorization (fun z b => ι z (ψ b)) ⟨0, rational_point_extension.1⟩ li
  have hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, matrix_determinant_factorization.make_tuple (fun z b => ι z (ψ b)) fun a => π (l, a)) /
      (∏ l, matrix_determinant_factorization.make_tuple (fun z b => ι z (ψ b)) fun a => (l, a)) ∈ (Φ k ψ ι).toSubfield := fun π =>
    IntermediateField.subset_adjoin k _ ⟨π, rfl⟩
  refine ⟨matrix_determinant_factorization.product_determinants_nonzero ne (fun x => x) Function.injective_id _, fun Λ' _ e => IntermediateField.adjoin_le_iff.2 ?_, fun four_element_fin_vector e =>
    matrix_determinant_factorization.extend_derivations_to_adjoin ⟨0, rational_point_extension.1⟩ ne hF four_element_fin_vector e (⨆ i, (ι (e i)).fieldRange).toSubfield fun i b =>
      le_iSup (fun i => (ι (e i)).fieldRange) i ⟨ψ b, rfl⟩⟩
  rintro _ ⟨π, rfl⟩
  exact matrix_determinant_factorization.sub_2 ⟨0, rational_point_extension.1⟩ ne hF e e.injective π

end derivation_approximation_framework.wronskian_derivation_frames
