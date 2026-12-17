import Proofs.bilinear_form_box_bounds_2
import Proofs.matrix_submodule_rank_2
import Proofs.adjugate_matrix_submodule

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

def upper_triangular_unipotent_matrix_degree_bound_main_assembly {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def mapped_subgroup_via_unipotent {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.atom_collection e).map (quotient_alg_hom_cyclotomic_quotient_ring_construction (left_J_negation (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
