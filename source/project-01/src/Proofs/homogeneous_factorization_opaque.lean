import Proofs.derivation_approximation
import Proofs.transcendence_basis_transfer

set_option autoImplicit false
namespace derivation_approximation_framework.computable_field_resolution
theorem chart_map_fderiv_chain_rule : derivation_approximation_framework.homogeneous_polynomial_factorization_derivation_approximation_framework := by
  intro Ω R _ _ _ _ _ κ _ _ y D h M x l J w d hd d0
  exact transcendence_basis_factorization w h.tb (card_product_bound_T Ω x) (fun b => Submodule.subset_span ⟨J b, rfl⟩) hd d0
end derivation_approximation_framework.computable_field_resolution
