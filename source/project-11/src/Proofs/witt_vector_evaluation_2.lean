import Proofs.witt_vector_polynomial_3
import Proofs.teichmuller_witt_expansion
import Proofs.nullspace_degree_bound
import Proofs.witt_vector_conjecture

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def eval_witt_vector_polynomial_map (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    witt_vector_family p (variable_type_height_and_lattice_definitions N q d × Fin d) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, x.2))
    (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂ x.1)

def witt_vector_linear_combination_witt_vector_filtration_2 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_family p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
      index_type_injections N q d × Fin d => m)
    (a b) * teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y b j, i)

def scaled_witt_vector_evaluation (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => m) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
        index_type_injections N q d × Fin d => m :=
  map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t *
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => m) (witt_vector_linear_combination_witt_vector_filtration_2 p N q d m i a) P

def inverse_matrix_witt_map (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
  ((B f).map (σ i))⁻¹
end

def witt_product_of_frobenius_powers (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1 :=
  map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i : Fin d, X (index_type_injections.constant_1, i) ^ cubic_expansion_param N q d t * X (index_type_injections.g, i) ^ composite_bound_function_witt_vector_filtration_2 N q d t)

def witt_product_of_aeval (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1 :=
  map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i : Fin d, aeval ![X (index_type_injections.a, i), X (index_type_injections.var_four, i)] (h i))

def degree_bound_exponent_witt_vector_filtration_2 (N q d t : ℕ) : ℕ :=
  (cubic_expansion_param N q d t * (scaled_product_param N q d t + 1) + triple_product_param N q d t + count_times_N_times_f N q t + q_times_N N q t + 4) ^ 4

def half_degree_bound (N q d t u : ℕ) : ℕ := grand_bound_to_the_eight N q d t u / 2

def approximation_existence_statement_witt_vector_filtration_2 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], grand_bound_to_the_eight N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1)
    (γ : ℝ), P ∈ weight_eq_submodule p _ _ 1 γ → γ ≤ triple_product_param N q d t →
    (∀ f j, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N
        (inverse_matrix_witt_map p N q d σ B i f)) P ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions {j}) (scaled_offset N q t * cubic_expansion_param N q d t)) →
    ∃ R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1,
      R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t) ∧ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun x => node_weight_assignment N q d t c h' x.1)
          (weighted_sum_sequence N q d t u h' 0 / d) ∧
      scaled_witt_vector_evaluation p N q d t (squared_base_times_linear_param N q t + 1) i a P - R' ∈
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t)

def ideal_containment_statement_witt_vector_filtration_2 : Prop :=
  evaluation_factorization_conjecture → differential_operator_height_bound_polynomial_system_degree_bounds_3 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime],
      grand_bound_to_the_eight N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1)
    (γ : ℝ), P ∈ weight_eq_submodule p _ _ 1 γ → γ ≤ triple_product_param N q d t →
    (∀ f j, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N
        (inverse_matrix_witt_map p N q d σ B i f)) P ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions {j}) (scaled_offset N q t * cubic_expansion_param N q d t + 1)) →
    scaled_witt_vector_evaluation p N q d t (squared_base_times_linear_param N q t + 1) i a P ∈
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.constant_2, i)) ^ cubic_expansion_param N q d t} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_witt_vector_filtration_2 N q d t)

def homogeneous_polynomial_existence_witt_vector_filtration_2 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], grand_bound_to_the_eight N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N),
    pair_element ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ composite_bound_function_witt_vector_filtration_2 N q d t) ∧
    witt_product_of_frobenius_powers p N q d t * witt_product_of_aeval p N q d t h ∈
      (define_null_submodule p N q d σ (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u) (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
          (node_weight_assignment N q d t c h') (weighted_sum_sequence N q d t u h') (secondary_sequence_with_step N q d t u) 1 ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (half_degree_bound N q d t u)

def frobenius_constant_coeff_ideal_membership_witt_vector_filtration_2 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
      (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (x : variable_type_height_and_lattice_definitions N q d) (i : Fin d), 1 ≤ grand_bound_to_the_eight N q d t u →
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (map ((iterateFrobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p (squared_base_times_linear_param N q t)).comp
                 ((WittVector.constantCoeff).comp (σ i)))
               (rename (fun l => (l, i)) (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂ x))) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
        (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))

def main_hypothesis_chain_a_witt_vector_filtration_2_3 : Prop :=
  main_witt_vector_conjecture → evaluation_factorization_conjecture → differential_operator_height_bound_polynomial_system_degree_bounds_3 → main_lemma_statement → frobenius_constant_coeff_ideal_membership_witt_vector_filtration_2 → approximation_existence_statement_witt_vector_filtration_2 →
      ideal_containment_statement_witt_vector_filtration_2 → homogeneous_polynomial_existence_witt_vector_filtration_2

def main_hypothesis_chain_b_witt_vector_filtration_2 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (cubic_expansion_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t) : ℕ) +
        4 * (recursive_sequence_bound_witt_vector_filtration_2 N q d t u (d + 1) + step_increment_witt_vector_filtration_2 N q d t u (d + 1) + composite_bound_function_witt_vector_filtration_2 N q d t + 2) ≤ half_degree_bound N q d t u ∧
      2 * half_degree_bound N q d t u ≤ grand_bound_to_the_eight N q d t u

def main_hypothesis_chain_c : Prop := homogeneous_polynomial_existence_witt_vector_filtration_2 → key_ideal_membership_proposition → main_hypothesis_chain_b_witt_vector_filtration_2 → frobenius_constant_coeff_ideal_membership_witt_vector_filtration_2 → main_existence_statement_witt_vector_filtration_2

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
