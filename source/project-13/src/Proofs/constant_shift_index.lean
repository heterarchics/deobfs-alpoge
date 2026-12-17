import Proofs.monomial_system_indices

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

abbrev ring_dim (r m : ℕ) : index_type_convenience r → ℕ := fun _ => m + 1

end bounded_height_framework.A
