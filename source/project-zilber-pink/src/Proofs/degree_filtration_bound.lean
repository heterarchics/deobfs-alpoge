import Proofs.finite_sum_to_real

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def d_equals_sum_over_steps : Prop :=
  ∀ (A : masking_structure) (y : A.M.F) (R : ℕ), A.finite_step_range_condition y → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.degree_2 (y.step i)

def log_two_hr_nonneg_lemma : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ), e ≤ 2 * E.is_real_vector + 1 → 1 ≤ E.is_real_vector →
    ∑ v, -A.D (E.z v) - 300 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ A.dg.deg (E.atom_collection e)

def degree_subadditivity_under_map : Prop :=
  ∀ (A : masking_structure) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
    A.dg.deg S + A.B.delta_i (padic_matrix_height_bounds.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).preimage_2 (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 e))) +
        A.dg.deg (S.map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 e))) + 2 * entropy_bound_m (e + 1)

def matrix_product_submodule_recovery : Prop :=
  ∀ (A : masking_structure) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
    A.dg.deg (S.map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.matrix_succ_pred_embedding e))) ≤ A.dg.deg S + 2 * entropy_bound_m (2 * e + 1)

def prime_sum_degree_bound : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k), E.bounded_prime_predicate (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (e + 1)) (E.atom_collection (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.atom_collection e) - A.dg.deg (E.atom_collection (e + 1)) + A.degree_2 ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - e)) +
        4 * entropy_bound_m (2 * e + 2)

def elliptic_integral_height_bounds : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k), E.bounded_prime_predicate (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, sum_to_real A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.box_sum_over_finite_set (0, 1)) + 400 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
