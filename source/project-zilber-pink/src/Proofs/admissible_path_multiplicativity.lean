module

public import Proofs.lift_distance_isometry
import Proofs.measure_product_multiplicative

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace mass_distribution_structure_entropy_decomposition_determinant_3
variable {m : mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant} {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : m.tendsto_lift_limit J)
  (h : entropy_axioms_full path_x.exact_normal_structure J Δ)
  {M : finite_strict_complete_distance.{0} ℚ} {F : path_x pair_index_type_entropy_decomposition_determinant → M.F} (r : structure_lt_m path_x.exact_normal_structure J M F)
include left_kernel_of_one_minus_eps h r
theorem tendsto_lift_limit.height_prod_le : product_multiplicativity_entropy_decomposition_determinant path_x.exact_normal_structure F :=
  left_kernel_of_one_minus_eps.admissible_path_product_multiplicativity_holds h r
end mass_distribution_structure_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
