import Proofs.degree_filtration_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def step_bound_property_degree_bound_main_theorems_2 : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (s : A.F) (j : ℕ), 2 ≤ k → E.bounded_prime_predicate (s, 1) →
    E.atom_collection (j + 1) ≤ (matrix_step_filtration_foundations.singletons_iInf fun i : Fin (j + 1) =>
      (E.box_sum_over_finite_set (s, 1)).step ((E.is_real_vector : ℝ) - j - (i : ℕ) * k)).map (matrix_step_filtration_foundations.left_J_negation !![1, -s; 0, 1] (j + 1))

def relation_bound_property : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) (s u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.bounded_prime_predicate (0, 1) → E.bounded_prime_predicate ((s : A.F), 1) →
    (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ ((E.box_sum_over_finite_set (0, 1)).step ((E.is_real_vector : ℝ) - j)))
      (A.B.conjugate_tau ℓ ((E.box_sum_over_finite_set ((s : A.F), 1)).step ((E.is_real_vector : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.filter_add_step ℓ).T.o) ≤
      A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
