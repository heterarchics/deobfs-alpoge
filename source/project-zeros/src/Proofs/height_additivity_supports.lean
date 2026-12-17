module

public import Proofs.matroid_entropy_localization
public import Proofs.empty_module_16
import Proofs.independent_subobject_families

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem matroid_structure_entropy_decomposition_determinant_3.height_additivity_on_disjoint_supports (A : matroid_structure_entropy_decomposition_determinant_3) {k} (E E' E'' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (I I' : Finset pair_index_type_entropy_decomposition_determinant)
    (hI : Disjoint I I')
    (h : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v)
    (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).support_pair p = (E.h A.mass).support_pair p ⊞₂ (E'.h A.mass).support_pair p := by
  exact matrix_step_filtration_foundations.add (fun S T hS hT => A.prod.indep_2 hI S hS T hT) E E' E'' h h' hg hz p hp
end entropy_decomposition_determinant
