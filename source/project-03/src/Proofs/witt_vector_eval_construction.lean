module
public import Proofs.lattice_height_definitions
public import Proofs.teichmuller_witt_construction
public import Proofs.nullstellensatz_height
public import Proofs.matrix_witt_evaluation_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def eval_matrix_witt_vector (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    tree_truncation_data p (variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, x.2))
    (parametrized_polynomial_family N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂ x.1)

def witt_vector_sum_construction (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    tree_truncation_data p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => m)
    (a b) * teichm_ller_lift p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y b j, i)

def polynomial_evaluation_composition (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => m) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => m :=
  map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.constant_1, i)) ^ cubic_expression N q d t *
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => m) (witt_vector_sum_construction p N q d t m i a) P

def inverse_mapped_matrix (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
  ((B f).map (σ i))⁻¹
end

def product_of_polynomials_height_and_lattice_definitions (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1 :=
  map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i : Fin d, X (case_sum_type.constant_1, i) ^ cubic_expression N q d t * X (case_sum_type.g, i) ^ auxiliary_degree_composition N q d t)

def aeval_product_construction (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1 :=
  map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i : Fin d, aeval ![X (case_sum_type.a, i), X (case_sum_type.var_four, i)] (h i))

def degree_bound_exponent_height_and_lattice_definitions (N q d t : ℕ) : ℕ :=
  (cubic_expression N q d t * (linear_in_d_bound N q d t + 1) + scaled_cubic N q d t + triple_product_height_and_lattice_definitions N q t + scaled_power_bound_height_and_lattice_definitions N q t + 4) ^ 4

def half_of_bound (N q d t u : ℕ) : ℕ := large_bound_to_eighth N q d t u / 2

def main_approximation_statement_height_and_lattice_definitions : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], large_bound_to_eighth N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => power_of_four_bound N q t + 1)
    (γ : ℝ), P ∈ weight_eq_submodule p _ _ 1 γ → γ ≤ scaled_cubic N q d t →
    (∀ f j, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (inverse_mapped_matrix p N q d σ B i f)) P ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions {j}) (scaled_offset N q t * cubic_expression N q d t)) →
    ∃ R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1,
      R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_height_and_lattice_definitions N q d t) ∧ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun x => case_split_real_bound N q d t c h' x.1) (recursive_real_sequence_height_and_lattice_definitions N q d t u h' 0 / d) ∧
      polynomial_evaluation_composition p N q d t (power_of_four_bound N q t + 1) i a P - R' ∈
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (large_bound_to_eighth N q d t u)
          (eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_height_and_lattice_definitions N q d t)

def submodule_membership_statement_height_and_lattice_definitions : Prop :=
  derivative_support_bound → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], large_bound_to_eighth N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => power_of_four_bound N q t + 1)
    (γ : ℝ), P ∈ weight_eq_submodule p _ _ 1 γ → γ ≤ scaled_cubic N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ squared_growth_rate_bound N t) →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (monomial_witt_polynomial p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N e)
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (inverse_mapped_matrix p N q d σ B i f)) P) ∈
        support_restriction_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N ((scaled_offset N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - offset_bound_height_and_lattice_definitions N q) * cubic_expression N q d t +
          (power_of_four_bound N q t + 1) * (squared_growth_rate_bound N t + 1))) →
    polynomial_evaluation_composition p N q d t (power_of_four_bound N q t + 1) i a P ∈
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.constant_2, i)) ^ cubic_expression N q d t} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (large_bound_to_eighth N q d t u)
          (eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_height_and_lattice_definitions N q d t)

def main_existence_statement_height_and_lattice_definitions_2 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], large_bound_to_eighth N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N),
    pair_element ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ auxiliary_degree_composition N q d t) ∧
    product_of_polynomials_height_and_lattice_definitions p N q d t * aeval_product_construction p N q d t h ∈
      (null_submodule_construction p N q d (squared_growth_rate_bound N t) σ (power_of_four_bound N q t + 1) (large_bound_to_eighth N q d t u) (parametrized_polynomial_family N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
          (case_split_real_bound N q d t c h') (recursive_real_sequence_height_and_lattice_definitions N q d t u h') (recursive_sequence_step N q d t u) 1 ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (large_bound_to_eighth N q d t u)
          (eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (half_of_bound N q d t u)

def frobenius_membership_statement : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (x : variable_sum_type N q d (squared_growth_rate_bound N t)) (i : Fin d), 1 ≤ large_bound_to_eighth N q d t u →
    map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (map ((iterateFrobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p (power_of_four_bound N q t)).comp ((WittVector.constantCoeff).comp (σ i)))
               (rename (fun l => (l, i)) (parametrized_polynomial_family N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂ x))) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (large_bound_to_eighth N q d t u)
        (eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))

def main_implication_chain_height_and_lattice_definitions_2 : Prop :=
  main_existence_statement_height_and_lattice_definitions_3 → derivative_support_bound → evaluation_vanishing_bound → main_theorem_statement_height_and_lattice_definitions → frobenius_membership_statement → main_approximation_statement_height_and_lattice_definitions → submodule_membership_statement_height_and_lattice_definitions → main_existence_statement_height_and_lattice_definitions_2

def parameter_bound_statement : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (cubic_expression N q d t + auxiliary_degree_composition N q d t) : ℕ) +
        4 * (recursive_sequence_height_and_lattice_definitions N q d t u (d + 1) + recurrence_term N q d t u (d + 1) + auxiliary_degree_composition N q d t + 2) ≤ half_of_bound N q d t u ∧
      2 * half_of_bound N q d t u ≤ large_bound_to_eighth N q d t u

def secondary_implication_chain_height_and_lattice_definitions_2 : Prop := main_existence_statement_height_and_lattice_definitions_2 → main_nullstellensatz_statement_height_and_lattice_definitions → parameter_bound_statement → frobenius_membership_statement → main_existence_statement_height_and_lattice_definitions_4

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
