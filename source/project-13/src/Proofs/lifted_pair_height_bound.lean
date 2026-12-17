import Proofs.jacobian_height_bound
import Proofs.height_bound_system

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module V V.height_bound_system

def equal_sums_powers_main : Prop := ∀ zero_and_unit_vectors 𝒟 e B C, elimination_height_bound_height_bound_growth_functions zero_and_unit_vectors 𝒟 e B C →
  general_height_bound_statement zero_and_unit_vectors 𝒟 (ratio_mod_p e) (lift e B) (lift e C) ∧
      specialized_height_bound_3var zero_and_unit_vectors 𝒟 (ratio_mod_p e) (lift e B) (lift e C)

end bounded_height_framework.decomposition_data_divisor_weight_renamings
