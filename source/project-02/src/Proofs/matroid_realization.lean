module

public import Proofs.chain_matroid_nonempty
public import Proofs.cone_tower_covering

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

theorem real_structure_nonempty_matroid_realization_existence_3 : Nonempty τ.Real :=
  let ⟨P⟩ := τ.nonempty_given_rank
  let ⟨_, ⟨e⟩⟩ := P.N.tower_existence_from_integer P.chain_from_atTop_convergence
  P.real_structure_nonempty_matroid_realization_existence_3 e

end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
