module
public import Proofs.type_family_nonempty
public import Proofs.coefficient_shift_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace rank_function_structure_entropy_decomposition_determinant_2
variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T)

theorem nonempty_realization : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.type_family_nonempty
  obtain ⟨C, ⟨e⟩⟩ := admissible_lattice_structure_entropy_decomposition_determinant_3.exists_nonempty_module P.N P.to_witness
  exact P.nonempty_realization e

end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
