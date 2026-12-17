import Proofs.lattice_map_compatibility

namespace generic_point_structure

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def poly_degree_bound_structure (Ω : Matrix n n ℂ) (L : AddSubgroup (pair_of_rational_vectors n)) (F : V n → ℂ) : Prop :=
  structure_differentiable_at_zero Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ sqrt_eight_lambda_eta 1 (replace_form b) F = ε • F

structure galois_representation_structure_sigma_decomposition_and_lattice {M : field_structure_def} (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic) (Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ growth_condition_transcendence_degree_bounds_6 n)) :
    Prop where
  left_mult_conjugation : ∀ r, 2 ≤ r → theta_function_axiomatization r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, commutes_with_family E θ g.1 N U ∧ ∀ a : pair_of_rational_vectors n, N • a ∈ growth_condition_transcendence_degree_bounds_6 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  galois_fixed_matrix_entries : ∃ m, ∀ g : stabilizer_of_intermediate_field M, exists_large_prime_power_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  cast_to_complex : ∀ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, ∃ Ω F, symmetric_positive_definite_imaginary Ω ∧ poly_degree_bound_structure Ω (growth_condition_transcendence_degree_bounds_6 n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n,
    (∀ l ∈ growth_condition_transcendence_degree_bounds_6 n, U l ∈ growth_condition_transcendence_degree_bounds_6 n) ∧ ∀ a, N • a ∈ growth_condition_transcendence_degree_bounds_6 n → e (θ a) = F (replace_form (U a)) ∧
      ∀ b, N • b ∈ growth_condition_transcendence_degree_bounds_6 n → e (E (cross_term_matrix a b)) = ex (cross_term_matrix (U a) (U b))

structure noetherian_condition (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop where
  sg : symmetric_positive_definite_imaginary Ω
  ex : ∀ t, e (E t) = ex t
  coefficient_true_branch : ∀ a, relation_data_fast_growing_bounds_algebraic Ω (replace_form a) = c * e (θ a)

end generic_point_structure
