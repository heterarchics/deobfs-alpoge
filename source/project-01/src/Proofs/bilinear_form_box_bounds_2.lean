import Proofs.sieve_bilinear_intersection_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def shear_matrix_determinant : Prop :=
  ∀ (A : masking_structure) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.finite_step_range_condition (z v) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) → Nonempty (A.step_function_structure_matrix_step_filtration_foundations k R H N z)

def log_det_and_density_bounds : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound), (∀ v, s ≠ N v) →
    A.equivariant_module (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * log_house s + 2 * (k * R) * degree_dependent_constant A.F +
      error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H) (C.ef s)

def local_height_difference : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z),
    ∃ (f : A.homogeneous_prime_annihilator → ℝ) (g : Nat.Primes → ℝ), A.equiv_structure f g ∧
    is_admissible_log_weight g (2 * (k * R) * (∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H)) ∧ ∀ (P : A.homogeneous_prime_annihilator) (s : A.computable_with_exp_bound), 2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1))) → dist (A.fiber_map_x P (C.ef s))
        (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (z v)) (constant_term_to_one_point (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def degree_log_bound_bilinear_form_box_bounds : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.ef u) ≤ ∑ v, A.D (z v) +
      Real.log u * (hermitian_norm (C.ef u).shift_by_neg_mean * (∑ v, hermitian_norm (z v).shift_by_neg_mean - hermitian_norm (C.ef u).shift_by_neg_mean)) + (k + 1) * error_term_polynomial 2000 k R H

def prime_power_distance_bound_bilinear_form_box_bounds : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z), 2 ≤ k → (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    is_admissible_log_weight g (∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.ef 0))
        ((A.prime_subgroup q).nonunit_iff_has_zero ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.ef ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def step_function_existence : Prop :=
  ∀ (A : masking_structure) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (q : Nat.Primes) (s u : A.computable_with_exp_bound)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.prime_sum_log_relation q (u ^ G) ((C.ef 0).step a) ((C.ef s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.ef 0) + error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility
