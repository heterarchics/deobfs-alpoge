import Proofs.unipotent_matrix_subgroup
import Proofs.sieve_nonzero_edge_count

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

def degree_subtract_image_bound : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matrix_map_int_to_ring A.F t)) +
      A.B.galois_action_hom t S ≤ finite_strict_complete_distance.log_cubed_bound (S.map (matrix_map_int_to_ring A.F t)) * Real.log q + 2 * entropy_bound_m (Fintype.card ι + Fintype.card κ)

def degree_pullback_bound : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive Λ →
    A.dg.deg (matrix_submodule_construction.unit_graph_submodule (matrix_map_int_to_ring A.F t) Λ) ≤
      A.dg.deg (Λ.reindex_T (matrix_map_int_to_ring A.F t)) + entropy_bound_m (Fintype.card ι + Fintype.card κ)

def top_submodule_degree_invariance : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive Λ → 1 ≤ N → matrix_max_abs_entry t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).Sub_sum Λ).map (matrix_map_int_to_ring A.F (matrix_submodule_construction.encoding_to t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.local_relation_at_prime ℓ (matrix_submodule_construction.encoding_to t) ((⊤ : A.M.Sub ι).Sub_sum Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * entropy_bound_m (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.reindex_T (matrix_map_int_to_ring A.F t))

def degree_additivity_properties : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k), A.dg.deg (matrix_submodule_construction.lam E.z E.R) = ∑ v, -A.D (E.z v)

def degree_lower_bound_with_prime_correction : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.total_rank_sum → e ≤ 2 * E.total_rank_sum + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.local_relation_at_prime P (matrix_submodule_construction.encoding_to (matrix_submodule_construction.co E.degree_shifted_map E.R e))
      ((⊤ : A.M.Sub (Fin e)).Sub_sum (matrix_submodule_construction.lam E.z E.R))).toReal -
      90 * E.total_rank_sum ^ 2 * Real.log (2 * E.H * E.total_rank_sum) ≤ A.dg.deg (E.atom_collection e)

def degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2 : Prop := ∀ (A : masking_structure) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def degree_increment_bound : Prop :=
  ∀ (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (s : A.computable_with_exp_bound), E.twisted_all_steps_in_complement ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (mapped_subgroup_via_unipotent E s (e + 1)) ≤ A.dg.deg (mapped_subgroup_via_unipotent E s e) +
      A.degree_2 ((E.atom_collection (e + 1)).map (pair_to_monomial_matrix ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def degree_map_lower_bound : Prop :=
  ∀ (A : masking_structure) (s : A.computable_with_exp_bound) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
    A.dg.deg S - e * (e * (Real.log 2 + log_house s) + degree_dependent_constant A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (matrix_to_companion_matrix (upper_triangular_unipotent_matrix_degree_bound_main_assembly s) e)))

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
