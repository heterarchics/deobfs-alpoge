import Proofs.matrix_gramian_commutator
import Proofs.gram_determinant_props

namespace derivation_frame_existence.spectral_sl2_analytic

theorem main_result_fock_space_operator_algebra_3 : gramian_properties := fun _ _ _ _ x => ⟨exp_half_product.prop_case_split_when_p_true x, exp_half_product.nonneg_s x, exp_half_product.gram_det_le_product_of_norms x, exp_half_product.subst_scalar_commute x, exp_half_product.computable_pair_computable_function_closure_5_2 x, exp_half_product.extend_derivations_to_adjoin x⟩

end derivation_frame_existence.spectral_sl2_analytic
