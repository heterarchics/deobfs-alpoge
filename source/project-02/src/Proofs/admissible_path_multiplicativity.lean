module

public import Proofs.lift_distance_preservation
import Proofs.measure_disjoint_product

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace mass_distribution_structure_entropy_decomposition_determinant_3
variable {m : mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant} {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : m.tendsto_lift_limit J) (h : full_reduction_structure_axioms path_2.exact_normal_structure J Δ)
  {M : finite_strict_complete_distance.{0} ℚ} {F : path_2 pair_index_type_entropy_decomposition_determinant → M.F} (r : homogeneous_eval_membership_relation path_2.exact_normal_structure J M F)
include left_kernel_of_one_minus_eps h r
theorem tendsto_lift_limit.finprod_2 : product_multiplicativity_entropy_decomposition_determinant path_2.exact_normal_structure F := left_kernel_of_one_minus_eps.measure_extension_exists h r
end mass_distribution_structure_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
