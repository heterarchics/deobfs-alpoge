module

public import Proofs.adelic_local_measure
public import Proofs.empty_module_16
import Proofs.independent_measure_additivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem adelic_structure.height_additive_under_join (A : adelic_structure) {k} (E E' E'' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (I I' : Finset pair_index_type_entropy_decomposition_determinant) (hI : Disjoint I I')
    (h : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).support_pair p = (E.h A.mass).support_pair p ⊞₂ (E'.h A.mass).support_pair p :=
  matrix_step_filtration_foundations.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp

end entropy_decomposition_determinant
