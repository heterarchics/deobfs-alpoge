import Proofs.box_axioms_sieve

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def joint_deficiency_lower_bound : Prop :=
  ∀ (A : masking_structure) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.finite_step_range_condition y → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    is_admissible_log_weight (fun ℓ => A.B.Sub_scaled ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R)) ∧
    A.equiv_structure (fun P => dist (A.fiber_map_x P (y ⊞₂ z)) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P z) ^ 2)
        (fun ℓ => 8 * R * A.B.Sub_scaled ℓ y z) ∧
    A.equiv_structure (fun P => inner_product_form (A.fiber_map_x P y) (A.fiber_map_x P z) - inner_product_form y z) (fun ℓ => 4 * R * A.B.Sub_scaled ℓ y z)

def prime_defect_nonnegativity : Prop :=
  ∀ (A : masking_structure) (U U' : A.M.Sub Unit), A.sub_module_closure_inductive U → A.sub_module_closure_inductive U' →
    is_admissible_log_weight (fun ℓ => A.B.sup_relation_real ℓ U U') (4 - A.degree_2 U - A.degree_2 U') ∧
    A.degree_2 U + A.degree_2 U' - 4 ≤ A.degree_2 (U ⊔ U') ∧ A.degree_2 U + A.degree_2 U' - 4 ≤ A.degree_2 (U ⊓ U') ∧
    A.equiv_structure (fun P => valued_lattice.join_meet_val_diff (A.subgroup_map P (U ⊔ U')) (A.subgroup_map P U ⊔ A.subgroup_map P U'))
        (fun ℓ => A.B.sup_relation_real ℓ U U') ∧
    A.equiv_structure (fun P => valued_lattice.join_meet_val_diff (A.subgroup_map P (U ⊓ U')) (A.subgroup_map P U ⊓ A.subgroup_map P U'))
        (fun ℓ => A.B.sup_relation_real ℓ U U')

def step_function_integration : Prop :=
  ∀ (A : masking_structure) (y : A.M.F) (R : ℕ) (l : ℤ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → -A.degree_2 (y.step l) ≤ A.D y

def embedding_preservation : Prop :=
  ∀ (A : masking_structure) (y : A.A₀.M.F) (R : ℕ), A.A₀.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R → A.equivariant_module R (A.d₀.D y) (A.B.filter_from_extension y)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
