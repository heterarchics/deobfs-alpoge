import Proofs.degree_filtration_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def step_bound_property_degree_bound_main_theorems_2 : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (s : A.F) (j : ℕ), 2 ≤ k → E.exists_nonvanishing_homogeneous (s, 1) →
    E.atom_collection (j + 1) ≤ (matrix_step_filtration_foundations.singletons_iInf fun i : Fin (j + 1) =>
      (E.ef (s, 1)).step ((E.is_real_vector : ℝ) - j - (i : ℕ) * k)).map (matrix_step_filtration_foundations.left_J_negation !![1, -s; 0, 1] (j + 1))

def relation_bound_property : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) (s u : A.computable_with_exp_bound) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.exists_nonvanishing_homogeneous (0, 1) → E.exists_nonvanishing_homogeneous ((s : A.F), 1) →
    (A.prime_subgroup ℓ).T.rel (A.B.d_minus ℓ ((E.ef (0, 1)).step ((E.is_real_vector : ℝ) - j)))
      (A.B.d_minus ℓ ((E.ef ((s : A.F), 1)).step ((E.is_real_vector : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.prime_subgroup ℓ).T.o) ≤
      A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
