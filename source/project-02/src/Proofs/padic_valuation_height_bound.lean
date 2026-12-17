import Proofs.degree_filtration_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def padic_valuation_bound_per_level : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.twisted_all_steps_in_complement (0, 1) → u ≠ 0 →
    E.twisted_all_steps_in_complement ((u : A.F), 1) → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.make_bound_element e).local_energy_density 1 z R - z.step_mean * E.valuation_subring_ring_hom_quadratic_adjoin_valuation e) -
        2 * R * (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 e) (E.atom_collection e)).toReal ≤
      A.B.prime_eval_at_point ℓ ((E.atom_collection e).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev u e))) ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • z))

def padic_valuation_bound_summed : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.twisted_all_steps_in_complement (0, 1) → u ≠ 0 →
    E.twisted_all_steps_in_complement ((u : A.F), 1) → A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R →
    padicValInt ℓ u * ((E.h A.top_val).local_energy_density 1 z R - z.step_mean * ∑ v, (E.z v).step_mean) - 2 * R * sum_to_real A E ℓ ≤
      (A.prime_subgroup ℓ).b (E.ef ((u : A.F), 1)) ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • z))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
