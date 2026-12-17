import Proofs.degree_submodule_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

def injective_mod_p_reduction : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (π : A.homogeneous_prime_annihilator),
    2 * H < (π.1 : ℕ) → (∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res π.1).M k, C.E.ring_hom_on_valuation_subring π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def ring_hom_reduction_properties : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (P : Nat.Primes) (s : Finset (A.computable_with_exp_bound →+* witt_vector_over_Zp P))
    (E' : (A.computable_with_exp_bound →+* witt_vector_over_Zp P) → matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.ring_hom_on_valuation_subring ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, finite_strict_complete_distance.r_log_bound (E.atom_collection e) ≤ finite_strict_complete_distance.r_log_bound ((E' τ).atom_collection e)) ∧
    ∑ τ ∈ s, (finite_strict_complete_distance.r_log_bound ((E' τ).atom_collection e) - finite_strict_complete_distance.r_log_bound (E.atom_collection e)) ≤
      A.dim * (A.B.local_relation_at_prime P (matrix_submodule_construction.encoding_to (matrix_submodule_construction.co E.degree_shifted_map E.R e))
        ((⊤ : A.M.Sub (Fin e)).Sub_sum (matrix_submodule_construction.lam E.z E.R))).toReal

def reduction_measure_inequalities : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (π : A.homogeneous_prime_annihilator) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res π.1).M k) (s : A.computable_with_exp_bound), E.ring_hom_on_valuation_subring π E' →
    E'.exists_nonvanishing_homogeneous (Pair.project_x π s, 1) →
    dist (A.fiber_map_x π (E.ef ((s : A.F), 1))) (E'.ef (Pair.project_x π s, 1)) ^ 2 ≤
      4 * E.is_real_vector * ∑ j ∈ Finset.range (2 * E.is_real_vector), (finite_strict_complete_distance.r_log_bound ((E'.atom_collection (j + 1))) - finite_strict_complete_distance.r_log_bound (E.atom_collection (j + 1)))

def pairing_normalize_second_component_2 : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (π : A.homogeneous_prime_annihilator)
    (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.A₀.res π.1).M k) (s : A.computable_with_exp_bound), C.E.ring_hom_on_valuation_subring π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.exists_nonvanishing_homogeneous (Pair.project_x π s, 1) →
    mackey_prime_characteristic π.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod π.1)) (fun v => A.fiber_map_x π (z v)) (constant_term_to_one_point (π.2 s)) =
      E'.ef (Pair.project_x π s, 1)

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
