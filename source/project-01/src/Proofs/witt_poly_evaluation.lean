import Proofs.witt_vector_weight_bounds_4

noncomputable section
namespace bounded_height_framework_2.D
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def fin_three_to_fin_five_embedding : Fin 3 → Fin 5 := ![0, 1, 2]

def main_result_3_2 (l : Fin 5) (j : Fin 2) : tree_node_tree_pullback_submodule uniform_degree_two := ⟨(l, (j : ℕ)), j.isLt⟩

def rename_to_witt_poly (K : Type) [CommRing K] : uniform_bounded_choice K →ₐ[K] computable_with_exp_bound K uniform_degree_two := MvPolynomial.rename fun v => main_result_3_2 (fin_three_to_fin_five_embedding v.1) v.2

def witt_coeff_extraction_root_height_bounds_3 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (fin_three_to_fin_five_embedding v.1)).coeff v.2

def eval2_witt_map_root_height_bounds_3 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (computable_with_exp_bound K uniform_degree_two) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two K) (sq_2 G m0 q)

def coeff_of_eval2_result (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    uniform_bounded_choice K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (witt_vector_generator_root_height_bounds_3_2 p K) (eval_substitute_x1 G)).coeff i

def witt_polynomial_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    monic_homogeneous_degree_structure a N G →
    (eval_substitute_x1 G).IsWeightedHomogeneous (third_moment_residual a) (a * N) ∧
    MvPolynomial.map witt_vector_constant_coeff (eval_substitute_x1 G) = eval_substitute_x1 (G.map (MvPolynomial.map witt_vector_constant_coeff)) ∧
    (∀ i < 2, rename_to_witt_poly K (coeff_of_eval2_result p K G i) = (eval2_witt_map_root_height_bounds_3 p K G m0 0).coeff i) ∧
    (eval2_witt_map_root_height_bounds_3 p K G m0 1).coeff 0 = MvPolynomial.C (witt_vector_constant_coeff m0) -
      (MvPolynomial.X (main_result_3_2 3 0) * MvPolynomial.X (main_result_3_2 0 0) + MvPolynomial.X (main_result_3_2 4 0) * MvPolynomial.X (main_result_3_2 2 0)) ∧
    (∀ P : uniform_bounded_choice K, ev K uniform_degree_two ζ (rename_to_witt_poly K P) = MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) P) ∧
    (MvPolynomial.eval ζ (sq_2 G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (coeff_of_eval2_result p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : uniform_bounded_choice K), P.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) e →
      rename_to_witt_poly K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K (wt a) ((e : ℝ) / p) ∧ rename_to_witt_poly K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 ((e : ℝ) / p)) ∧
    d_minus p uniform_degree_two K (MvPolynomial.X 0) = rename_to_witt_poly K (MvPolynomial.X (0, 0)) ^ p

def weighted_homogenization_evaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (index_type_a_index_type_construction : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N index_type_a_index_type_construction C0 → (eval_substitute_x1 index_type_a_index_type_construction).IsWeightedHomogeneous (third_moment_residual a) (a * N) →
    main_structural_hypotheses p a N (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) b (aeval_to_iterated_polynomial C0)
      (aeval_to_polynomial (project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))) →
    (project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))).IsHomogeneous
      (a * N * (N - 1)) →
    defining_derivation p K (coeff_of_eval2_result p K index_type_a_index_type_construction 1) = -(rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) ^ (p - 1) *
      defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))) ∧
    (defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * (N - 1)) ∧
    (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * N) ∧
    (coeff_of_eval2_result p K index_type_a_index_type_construction 1).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)))) ≠ 0 →
      eval_polynomial_at_pair (map_aeval_to_polynomial (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (aeval_to_polynomial (project_x (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff)) (derivative (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (index_type_a_index_type_construction.map (MvPolynomial.map witt_vector_constant_coeff))))) ≠ 0)

def ideal_membership_decomposition_root_height_bounds_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (kronecker_delta_index period_matrix_col0 Q : uniform_bounded_choice K) (Δ : MvPolynomial (Fin 2) K), proj_properties → proj_weighted_homogeneity → homogeneous_ideal_membership_decomposition_root_height_bounds_3 → 1 ≤ a → 1 ≤ N →
    defining_derivation p K kronecker_delta_index ≠ 0 → defining_derivation p K period_matrix_col0 = -(kronecker_delta_index ^ (p - 1) * defining_derivation p K kronecker_delta_index) →
    (defining_derivation p K kronecker_delta_index).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * (N - 1)) → kronecker_delta_index.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * N) →
    period_matrix_col0.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (a * N)) → Q.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (arithmetic_expression_p_a_N p a N) →
    Δ.IsHomogeneous δ →
    rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (arithmetic_expression_p_a_N p a N + nat_index_eq p N), kronecker_delta_index, period_matrix_col0} →
    ∃ P A mu_prime_at_base weighted_finsupp_sum_def : uniform_bounded_choice K, P.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * term_nat_zero a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ kronecker_delta_index = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (defining_derivation p K kronecker_delta_index) ^ (2 * p) * MvPolynomial.eval ξ Q ^ spectral_decomposition_core a N) ∧
      rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * spectral_decomposition_core a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (term_nat_zero a N + 1)) + mu_prime_at_base * kronecker_delta_index ^ p + weighted_finsupp_sum_def * period_matrix_col0 ∧
      A.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (spectral_decomposition_core a N * δ + term_nat_zero a N) - p * (term_nat_zero a N + 1)) ∧
      mu_prime_at_base.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (spectral_decomposition_core a N * δ + term_nat_zero a N) - p * (a * N)) ∧
      weighted_finsupp_sum_def.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (spectral_decomposition_core a N * δ + term_nat_zero a N) - p * (a * N))

def submodule_membership_from_decomposition_root_height_bounds_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (computable_with_exp_bound K uniform_degree_two)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A mu_prime_at_base weighted_finsupp_sum_def : computable_with_exp_bound K uniform_degree_two)
    (δ T n c k : ℕ), bivariate_homogeneous_decomposition_root_height_bounds_3_3 → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (main_result_3_2 3 0) * MvPolynomial.X (main_result_3_2 0 0) + MvPolynomial.X (main_result_3_2 4 0) * MvPolynomial.X (main_result_3_2 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 n → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c → mu_prime_at_base ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c → weighted_finsupp_sum_def ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (main_result_3_2 0 0), MvPolynomial.X (main_result_3_2 2 0)] Δ ^ (p * T) * P =
      A * d_minus p uniform_degree_two K (MvPolynomial.X 0) ^ (n + 1) + mu_prime_at_base * (r 0).coeff 0 ^ p + weighted_finsupp_sum_def * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {d_minus p uniform_degree_two K (MvPolynomial.X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 k r) * weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 k

end bounded_height_framework_2.D
