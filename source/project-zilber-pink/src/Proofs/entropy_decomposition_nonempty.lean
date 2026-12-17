module

public import Proofs.admissible_path_multiplicativity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem mass_distribution_structure_entropy_decomposition_determinant_3.nonempty_entropy_decomposition_determinant_4 (m : mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant) : Nonempty valuation_model_structure_entropy_decomposition_determinant :=
  let ⟨J, Δ, left_kernel_of_one_minus_eps, h⟩ := m.exists_filter_and_sequence
  let ⟨M, F, r, gen⟩ := h.tov_nonempty is_entropy_decomposition_determinant_3
  ⟨⟨J, Δ, M, F, h, r, gen, left_kernel_of_one_minus_eps.height_prod_le h r, left_kernel_of_one_minus_eps.add h r, left_kernel_of_one_minus_eps.lift h r, left_kernel_of_one_minus_eps.lift_distance_isometry h r⟩⟩
end entropy_decomposition_determinant
