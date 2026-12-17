module
public import Proofs.witt_vector_polynomial_eval

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

def frobenius_coefficient_identities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    conjugate_tau p (ring_dim r m) K (map (twisted_gl_map p K m) (ρ j)) ∈ submodule_from_polys p K r m k ρ

def witt_vector_map_rename_properties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (i : Fin d),
    (submodule_from_polys p K r m k (ρ i)).map (alg_hom_extension p K d r m i).toLinearMap ≤ submodule_from_polynomials p K d r m k ρ ∧
    (∀ f : MvPolynomial (move_type r) K,
      alg_hom_extension p K d r m i (conjugate_tau p (ring_dim r m) K f) = conjugate_tau p (constant_level_map d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : move_type r → ℝ) (x : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)), Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ x →
      alg_hom_extension p K d r m i Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K (fun y => τ y.1) x

def bivariate_poly_degree_swap : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (move_type r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (move_type.index_zero_index_type_constructors_3, i) ^ δ i =
        evaluate_two_var_poly K d r h i * Q₁ + X (move_type.index_zero_index_type_constructors_3, i) ^ G * Q₂ + quadratic_relation_polynomial_weighted_homogeneous_ideal_bound K d r c i * Q₃

def finite_prod_pow_erase_swap : Prop :=
  ∀ (K : Type) [Field K] (d r root_of_power_in_ring_of_integers : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    factored_polynomial K d r root_of_power_in_ring_of_integers E h δ d = ∏ i, X (move_type.index_zero_index_type_constructors_3, i) ^ total_degree_formula d root_of_power_in_ring_of_integers E δ i

end bounded_height_framework.height_bound_framework.polynomial_data_structure
