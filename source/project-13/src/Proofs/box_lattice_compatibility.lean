import Proofs.metric_sublattice_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def box_lattice_compatibility : Prop :=
  ∀ (A : masking_structure) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    A.equiv_structure (fun P => valued_lattice.join_meet_val_diff (A.subgroup_map P (U ⊔ U')) (A.subgroup_map P U ⊔ A.subgroup_map P U')) (fun ℓ => A.B.sup_relation_real ℓ U U') ∧
    A.equiv_structure (fun P => valued_lattice.join_meet_val_diff (A.subgroup_map P (U ⊓ U')) (A.subgroup_map P U ⊓ A.subgroup_map P U')) (fun ℓ => A.B.sup_relation_real ℓ U U')

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.Box
