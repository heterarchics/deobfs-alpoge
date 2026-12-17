import Proofs.degree_filtration_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def linear_form_eval_degree_bound_main_theorems {A : masking_structure} {k : ℕ} (E : A.B.bounded_matrix_family k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.degree_shifted_map v 0 0 * p.1 + E.degree_shifted_map v 0 1 * p.2

def height_correction_term_height_correction_bilinear_congruence (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matrix_map_int_to_ring A.F t)) +
    A.B.galois_action_hom t S

def degree_drop_bound_degree_bound_main_theorems : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 → E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.total_rank_sum →
    height_correction_term_height_correction_bilinear_congruence A (E.atom_collection (j + 1)) (matrix_step_filtration_foundations.pair_to_monomial_matrix p (j + 1)) ≤
      j * ht p * finite_strict_complete_distance.log_cubed_bound ((E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j)) + 3 * entropy_bound_m (4 * E.total_rank_sum + 1)

def degree_drop_under_map_degree_bound_main_theorems_2 : Prop :=
  ∀ (A : masking_structure) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 → A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
    A.dg.deg (S.map (matrix_map_int_to_ring A.F (matrix_step_filtration_foundations.bidiagonal_matrix p.2 (-p.1) e))) ≤ A.dg.deg S - finite_strict_complete_distance.log_cubed_bound S * ht p + 2 * entropy_bound_m (2 * e + 1)

def step_map_height_bounds : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).step_mean) * padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) *
        finite_strict_complete_distance.log_cubed_bound ((E.atom_collection e).map (matrix_map_int_to_ring A.F (matrix_step_filtration_foundations.pair_to_monomial_matrix p e))) -
      A.B.prime_eval_at_point ℓ ((E.atom_collection e).map (matrix_map_int_to_ring A.F (matrix_step_filtration_foundations.pair_to_monomial_matrix p e)))
        ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.local_relation_at_prime ℓ (matrix_step_filtration_foundations.pair_to_monomial_matrix p e) (E.atom_collection e)).toReal

def filtration_step_height_bounds : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ), IsCoprime p.1 p.2 →
    E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.atom_collection (j + 1)) - A.dg.deg (E.atom_collection j) + finite_strict_complete_distance.log_cubed_bound (E.atom_collection j) * ht p - 2 * entropy_bound_m (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) * Real.log ℓ) *
          finite_strict_complete_distance.log_cubed_bound ((E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.prime_eval_at_point ℓ ((E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j))
          ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)) -
        height_correction_term_height_correction_bilinear_congruence A (E.atom_collection (j + 1)) (matrix_step_filtration_foundations.pair_to_monomial_matrix p (j + 1)) ≤
      A.degree_2 ((E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j))

def bilinear_form_sum_decomposition : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.atom_collection (2 * E.total_rank_sum)) + ht p * (poly_resultant (E.ef ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.total_rank_sum ^ 2) +
        (E.total_rank_sum + (E.ef ((p.1 : A.F), (p.2 : A.F))).step_mean) *
          ∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) * Real.log ℓ -
        200 * E.total_rank_sum ^ 2 * Real.log (2 * E.total_rank_sum) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.prime_subgroup ℓ).b (E.ef ((p.1 : A.F), (p.2 : A.F)))
          ((A.prime_subgroup ℓ).scale_selection ((padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) : ℝ≥0) • E.z v)) -
        A.D (E.ef ((p.1 : A.F), (p.2 : A.F)))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
