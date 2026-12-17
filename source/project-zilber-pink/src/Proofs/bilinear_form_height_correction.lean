import Proofs.degree_submodule_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

def height_correction_term_height_correction_bilinear_congruence (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matrix_map_int_to_ring A.F t)) +
    A.B.delta_i t S

def lattice_map_transform_properties : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.conjugate_tau ℓ (⊤ : A.M.Sub ι) = (A.filter_add_step ℓ).T.o.pow ι ∧ A.B.conjugate_tau ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.conjugate_tau ℓ (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub κ)) = A.B.conjugate_tau ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ ∧
    (A.B.conjugate_tau ℓ S).map t ≤ A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t))

def matrix_map_multiplicativity : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.local_relation_at_prime ℓ (s * t) S + A.B.local_relation_at_prime ℓ t (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.local_relation_at_prime ℓ s (S.map (matrix_map_int_to_ring A.F t)) + A.B.local_relation_at_prime ℓ t S

def relation_bound_matrix_map : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    q ≠ 0 → A.B.local_relation_at_prime ℓ (q • t) S =
      A.B.local_relation_at_prime ℓ t S + ENNReal.ofReal (padicValInt ℓ q * finite_strict_complete_distance.theta_log_map (S.map (matrix_map_int_to_ring A.F t)))

def bilinear_form_right_inverse_vanishing_height_correction_bilinear_congruence_3 : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.local_relation_at_prime ℓ t S = 0

def matrix_map_sub_height_kernel : Prop :=
  ∀ (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t - matrix_map_int_to_ring A.F t') (⊥ : A.M.Sub κ) → A.B.local_relation_at_prime ℓ t S = A.B.local_relation_at_prime ℓ t' S

def submodule_degree_invariance : Prop :=
  ∀ (A : masking_structure) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def matrix_product_submodule_identities : Prop :=
  ∀ (A : masking_structure) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S →
    height_correction_term_height_correction_bilinear_congruence A S (s * t) + height_correction_term_height_correction_bilinear_congruence A (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      height_correction_term_height_correction_bilinear_congruence A S t + height_correction_term_height_correction_bilinear_congruence A (S.map (matrix_map_int_to_ring A.F t)) s

def integer_matrix_invertibility : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) →
    height_correction_term_height_correction_bilinear_congruence A S g ≤ finite_strict_complete_distance.theta_log_map S * Real.log q + row_support_log_sum g

def block_diagonal_decomposition : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive X →
    height_correction_term_height_correction_bilinear_congruence A X (left_inclusion_matrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def height_correction_scalar_diagonal : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive K → q ≠ 0 →
    height_correction_term_height_correction_bilinear_congruence A K (q • right_inclusion_matrix κ ι) = finite_strict_complete_distance.theta_log_map K * Real.log |(q : ℝ)|

def height_correction_congruence_invariance : Prop :=
  ∀ (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t - matrix_map_int_to_ring A.F t') (⊥ : A.M.Sub κ) → height_correction_term_height_correction_bilinear_congruence A S t = height_correction_term_height_correction_bilinear_congruence A S t'

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
