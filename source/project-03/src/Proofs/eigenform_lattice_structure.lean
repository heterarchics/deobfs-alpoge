import Proofs.lattice_map_compatibility

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def poly_degree_bound_structure (Ω : Matrix n n ℂ) (L : AddSubgroup (pair_of_rational_vectors n)) (F : V n → ℂ) : Prop :=
  structure_differentiable_at_zero Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ alg_ev_map 1 (replace_form b) F = ε • F

structure galois_representation_structure_sigma_decomposition_and_lattice {M : intermediate_field_Q_galois_stabilizer_arithmetic} (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic) (Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)) :
    Prop where
  left_mult_conjugation : ∀ r, 2 ≤ r → theta_function_axiomatization r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, linear_map_compatibility_group_action_lifting E θ g.1 N U ∧ ∀ a : pair_of_rational_vectors n, N • a ∈ integer_lattice_vanishing_ideal_cone_geometry n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  galois_fixes_torsion_at_high_level_galois_lattice_torsion : ∃ m, ∀ g : stabilizer_of_intermediate_field M, exists_large_prime_power_condition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  embed_real_to_complex_complex_exponential_fundamentals : ∀ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, ∃ Ω F, symmetric_positive_definite_imaginary Ω ∧ poly_degree_bound_structure Ω (integer_lattice_vanishing_ideal_cone_geometry n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n,
    (∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry n, U l ∈ integer_lattice_vanishing_ideal_cone_geometry n) ∧ ∀ a, N • a ∈ integer_lattice_vanishing_ideal_cone_geometry n → e (θ a) = F (replace_form (U a)) ∧
      ∀ b, N • b ∈ integer_lattice_vanishing_ideal_cone_geometry n → e (E (alternating_dot_product a b)) = ex (alternating_dot_product (U a) (U b))

structure eigenform_compatibility_structure (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop where
  sg : symmetric_positive_definite_imaginary Ω
  ex : ∀ t, e (E t) = ex t
  sc_nnreal : ∀ a, gaussian_lattice_product Ω (replace_form a) = c * e (θ a)

end sigma_decomposition_and_lattice
