module
public import Proofs.coprime_factorization_bounds
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def auxiliary_bound_proposition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d ν : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), height_bound_framework d F → 3 ≤ d → 1 ≤ ν →
    (d + ν + 2) ^ 5 < p → polynomial_data_structure.algebraic_integer_discriminant_bounds p 1 1 F → ¬ (p : ℤ) ∣ x * y * eval_two_var F x y →
    ∃ (E : ℝ) (B : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two 2)),
      E ≤ (d + ν + 2) ^ 3 + Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ∧
      B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (E - ((d + ν + 2) ^ 3 : ℕ)) ∧
      map_stab p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈ weight_eq_submodule p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E ∧
      map_stab p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈
        ideal_from_witt_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two 2) 2 (witt_aeval_polynomial p 2 F) ν ∧
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two 2) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ![x, y])
        (map_stab p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ ((d + ν + 2) ^ 3) * B) ≠ 0

def evaluation_vanishing_proposition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : index_type_a_diophantine_approximation_bounds_3 R → ℤ)
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n), 1 ≤ n → (∀ j, eval z (constraint_polynomials_diophantine_approximation_bounds_3 F R j) = 0) →
    P ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P = 0

def multivariate_eval_consistency : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)),
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (evaluation_point_diophantine_approximation_bounds_3 r F x y))
      (rename_algebra_hom p n (r ^ 2 + 1) A) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ![x, y]) A

def main_lemma_implication : Prop :=
  polynomial_data_structure.discriminant_bound_for_good_primes → auxiliary_bound_proposition → approximation_existence_diophantine_approximation_bounds_3 → submodule_membership_power → graded_component_membership_diophantine_approximation_bounds_3 → evaluation_vanishing_proposition → multivariate_eval_consistency → bounded_counting_property_diophantine_approximation_bounds_3_2 → factorization_coprime_decomposition_diophantine_approximation_bounds_3_2 → pairwise_coprime_components →
    coprime_divisibility_property → ∀ (d k r ν e h : ℕ), 3 ≤ d → 3 ≤ ν → (d + ν + 2) ^ 5 ≤ k → 8 * d * (d + 1) ≤ k → 2 ≤ r →
      (r ^ 2 + 1) * ((d + ν + 2) ^ 3 + e) ≤ k → Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e →
      main_property_diophantine_approximation_bounds_3_3 2 d k r ((d + ν + 2) ^ 3) h e ν

def existence_of_parameters_diophantine_approximation_bounds_3 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ h e ν : ℕ, parameter_constraints_diophantine_approximation_bounds_3_4 2 d (complexity_threshold_value 2 d t) (complexity_base_n 2 d t) ((d + ν + 2) ^ 3) h e ν (κ + 1 / ((t : ℝ) + 1))
        (1 / ((t : ℝ) + 1)) ∧
      3 ≤ ν ∧ (d + ν + 2) ^ 5 ≤ complexity_threshold_value 2 d t ∧ 8 * d * (d + 1) ≤ complexity_threshold_value 2 d t ∧
      Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e

theorem main_theorem_diophantine_approximation_bounds_3_2 (hN : existence_of_parameters_diophantine_approximation_bounds_3) (hA : main_lemma_implication) (hB : polynomial_data_structure.discriminant_bound_for_good_primes) (hR : auxiliary_bound_proposition)
    (hS : approximation_existence_diophantine_approximation_bounds_3) (hY : submodule_membership_power) (hE : graded_component_membership_diophantine_approximation_bounds_3) (morphism_evaluation_at_points : evaluation_vanishing_proposition) (hM : multivariate_eval_consistency) (h1 : bounded_counting_property_diophantine_approximation_bounds_3_2)
    (h2 : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) (h3 : pairwise_coprime_components) (h4 : coprime_divisibility_property) : dimension_two_existence_claim := by
  intro d t hd κ hκ hβ
  obtain ⟨h, e, ν, hG, hν, h5, z_sub_x_ne_zero, he⟩ := hN d t hd κ hκ hβ
  exact ⟨_, h, e, ν, hG, hA hB hR hS hY hE morphism_evaluation_at_points hM h1 h2 h3 h4 d _ _ ν e h hd hν h5 z_sub_x_ne_zero hG.2.2.2.2.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.2.2.2.2.1 he⟩

end bounded_height_framework.diophantine_approximation_bounds_2
