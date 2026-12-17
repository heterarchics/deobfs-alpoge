import Proofs.witt_vector_weight_bounds_2

noncomputable section
namespace bounded_height_framework.D
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def fin_three_to_fin_five_embedding : Fin 3 → Fin 5 := ![0, 1, 2]

def restrict_upper (l : Fin 5) (j : Fin 2) : tree_node_tree_pullback_submodule uniform_degree_two := ⟨(l, (j : ℕ)), j.isLt⟩

def rename_to_witt_poly (K : Type) [CommRing K] : general_block_matrix K →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two := MvPolynomial.rename fun v => restrict_upper (fin_three_to_fin_five_embedding v.1) v.2

def witt_coeff_extraction_root_height_bounds_3 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (fin_three_to_fin_five_embedding v.1)).coeff v.2

def eval2_witt_map_root_height_bounds_3 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (teichm_ller_lift p uniform_degree_two K) (t_pow_r_eq G m0 q)

def coeff_of_eval2_result (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    general_block_matrix K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_product_of_t_minus_one_is_zero p K) (eval_substitute_x1 G)).coeff i

def witt_polynomial_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    monic_homogeneous_degree_structure a N G →
    (eval_substitute_x1 G).IsWeightedHomogeneous (W_cubed_zero a) (a * N) ∧
    MvPolynomial.map quotient_is_reduced (eval_substitute_x1 G) = eval_substitute_x1 (G.map (MvPolynomial.map quotient_is_reduced)) ∧
    (∀ i < 2, rename_to_witt_poly K (coeff_of_eval2_result p K G i) = (eval2_witt_map_root_height_bounds_3 p K G m0 0).coeff i) ∧
    (eval2_witt_map_root_height_bounds_3 p K G m0 1).coeff 0 = MvPolynomial.C (quotient_is_reduced m0) -
      (MvPolynomial.X (restrict_upper 3 0) * MvPolynomial.X (restrict_upper 0 0) + MvPolynomial.X (restrict_upper 4 0) * MvPolynomial.X (restrict_upper 2 0)) ∧
    (∀ P : general_block_matrix K, ev K uniform_degree_two ζ (rename_to_witt_poly K P) = MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) P) ∧
    (MvPolynomial.eval ζ (t_pow_r_eq G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (coeff_of_eval2_result p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : general_block_matrix K), P.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) e →
      rename_to_witt_poly K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K (wt a) ((e : ℝ) / p) ∧ rename_to_witt_poly K P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 ((e : ℝ) / p)) ∧
    conjugate_tau p uniform_degree_two K (MvPolynomial.X 0) = rename_to_witt_poly K (MvPolynomial.X (0, 0)) ^ p

def weighted_homogenization_evaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (diophantine_approximation_condition_form_preservation_diophantine : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N diophantine_approximation_condition_form_preservation_diophantine C0 → (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine).IsWeightedHomogeneous (W_cubed_zero a) (a * N) →
    main_structural_hypotheses p a N (eval_option_to_var (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))) b (aeval_to_iterated_polynomial C0)
      (aeval_to_polynomial (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))) →
    (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)))).IsHomogeneous
      (a * N * (N - 1)) →
    defining_derivation p K (coeff_of_eval2_result p K diophantine_approximation_condition_form_preservation_diophantine 1) = -(rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))) ^ (p - 1) *
      defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))) ∧
    (defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * (N - 1)) ∧
    (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)))).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * N) ∧
    (coeff_of_eval2_result p K diophantine_approximation_condition_form_preservation_diophantine 1).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)))) ≠ 0 →
      eval_polynomial_at_pair (eval_option_to_var (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (aeval_to_polynomial (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))) ≠ 0)

def ideal_membership_decomposition_root_height_bounds_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (w_is_grade_zero w_of_EE_identity Q : general_block_matrix K) (Δ : MvPolynomial (Fin 2) K), proj_properties → proj_weighted_homogeneity → homogeneous_ideal_membership_decomposition_root_height_bounds_3 → 1 ≤ a → 1 ≤ N →
    defining_derivation p K w_is_grade_zero ≠ 0 → defining_derivation p K w_of_EE_identity = -(w_is_grade_zero ^ (p - 1) * defining_derivation p K w_is_grade_zero) →
    (defining_derivation p K w_is_grade_zero).IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * (N - 1)) → w_is_grade_zero.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (a * N) →
    w_of_EE_identity.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (a * N)) → Q.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (weight_diagonal_matrix p a N) →
    Δ.IsHomogeneous δ →
    rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (weight_diagonal_matrix p a N + matrix_right_inverse p N), w_is_grade_zero, w_of_EE_identity} →
    ∃ P A mu_prime_at_base A_succ2_E1 : general_block_matrix K, P.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * d_scaler_nonzero a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ w_is_grade_zero = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (defining_derivation p K w_is_grade_zero) ^ (2 * p) * MvPolynomial.eval ξ Q ^ spectral_decomposition_core a N) ∧
      rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * spectral_decomposition_core a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (d_scaler_nonzero a N + 1)) + mu_prime_at_base * w_is_grade_zero ^ p + A_succ2_E1 * w_of_EE_identity ∧
      A.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (spectral_decomposition_core a N * δ + d_scaler_nonzero a N) - p * (d_scaler_nonzero a N + 1)) ∧
      mu_prime_at_base.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (spectral_decomposition_core a N * δ + d_scaler_nonzero a N) - p * (a * N)) ∧
      A_succ2_E1.IsWeightedHomogeneous (extended_weight_root_height_bounds_3 a p) (p * (spectral_decomposition_core a N * δ + d_scaler_nonzero a N) - p * (a * N))

def submodule_membership_from_decomposition_root_height_bounds_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A mu_prime_at_base A_succ2_E1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K uniform_degree_two)
    (δ T n c k : ℕ), bivariate_homogeneous_decomposition_root_height_bounds_3_3 → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (restrict_upper 3 0) * MvPolynomial.X (restrict_upper 0 0) + MvPolynomial.X (restrict_upper 4 0) * MvPolynomial.X (restrict_upper 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 n → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c → mu_prime_at_base ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c → A_succ2_E1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (restrict_upper 0 0), MvPolynomial.X (restrict_upper 2 0)] Δ ^ (p * T) * P =
      A * conjugate_tau p uniform_degree_two K (MvPolynomial.X 0) ^ (n + 1) + mu_prime_at_base * (r 0).coeff 0 ^ p + A_succ2_E1 * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {conjugate_tau p uniform_degree_two K (MvPolynomial.X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 k r) * weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 k

end bounded_height_framework.D
