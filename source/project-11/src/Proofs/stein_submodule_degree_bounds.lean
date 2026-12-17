import Proofs.growth_rate_bounds
import Proofs.height_lattice_definitions
import Proofs.index_type_convenience
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial _root_.NumberField bounded_height_framework

def multivariable_poly_construction (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d
    → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) : variable_sum_type N q d (squared_growth_rate_bound N t) → MvPolynomial (case_sum_type N q d (squared_growth_rate_bound
        N t)) R :=
  multivariate_polynomial_system_def R B h_lift_growth_bound M M₀ pair_element j₁ j₂ (linear_in_d_bound N q d t) (sum_adjusted_bound N q t) (triple_product_height_and_lattice_definitions N q t)

def null_stein_submodule (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (m k : ℕ)
    (ρ : variable_sum_type N q d r₁ → MvPolynomial (case_sum_type N q d r₁) R) (τ : case_sum_type N q d r₁ → ℝ) (γ : ℕ → ℝ) (g :
        ℕ → ℕ) :
    ℕ → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d r₁ × Fin d => m) :=
  null (ι := case_sum_type N q d r₁ × Fin d) (κ := variable_sum_type N q d r₁ × Fin d) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => teichm_ller_lift p (fun _ : case_sum_type N q d r₁ × Fin d => m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, x.2)) (ρ
          x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, map_stab p _ _ (X (select_variable_by_index j, i))) ^ g j)

def main_existence_statement_polynomial_system_degree_bounds_3 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], grand_bound_to_the_eighth N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N),
    pair_element ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (∏ i, X (case_sum_type.constant_1, i) ^ bound_expression_a N q d t * X (case_sum_type.g, i) ^ bound_expression_b N q d t * X (case_sum_type.var_four, i) ^ ex
                 i) ∈
      null_stein_submodule p N q d (squared_growth_rate_bound N t) σ (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
        (multivariable_poly_construction N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂) (case_wise_real_value N q d t c h') (recursive_real_sequence_polynomial_system_degree_bounds N q d t u h') (recursive_sequence_step N q d
            t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def norm_product_formula_polynomial_system_degree_bounds {N q d r₁ : ℕ} (z : case_sum_type N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀
    : ℤ) : ℤ :=
  Algebra.norm ℤ (z case_sum_type.constant_1) * Algebra.norm ℤ (z case_sum_type.g) * Algebra.norm ℤ (z case_sum_type.var_four) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure stein_condition_structure (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_lift_growth_bound : Fin d → Fin q) (M
    M₀ : ℤ)
    (pair_element : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : case_sum_type N q d (squared_growth_rate_bound N t) → 𝓞
                  F) : Prop where
  rel : ∀ x, eval z (multivariable_poly_construction N q d t (𝓞 F) B h_lift_growth_bound M M₀ pair_element j₁ j₂ x) = 0
  coeff : ∀ x a, height_bound_monomial_system.log_house ((multivariable_poly_construction N q d t (𝓞 F) B h_lift_growth_bound M M₀ pair_element j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, height_bound_monomial_system.log_house (z l) ≤ case_wise_real_value N q d t c h' l * J
  weight : ∀ l, case_wise_real_value N q d t c h' l ≤ grand_bound_to_the_eighth N q d t u
  tuple_2 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  discriminant_valuation_bound_lex_gamma_valuation_homomorphism : pair_element ≤ d
  nonsingular_implies_nonzero_entry : j₁ ≠ j₂
  index_to_variable : ∀ j ≤ d, bounded_height_framework.negation_vector (Algebra.norm ℤ (z (select_variable_by_index j))) ≤ (grand_bound_to_the_eighth N q d t u :
                    ℝ) * J ∧ 0 ≤ recursive_real_sequence_polynomial_system_degree_bounds N q d t u h' j ∧
    recursive_real_sequence_polynomial_system_degree_bounds N q d t u h' j + 1 / (grand_bound_to_the_eighth N q d t u : ℝ) ≤ recursive_sequence_step N q d t u j * (bounded_height_framework.negation_vector (Algebra.norm ℤ
        (z (select_variable_by_index j))) / J)
  ne : norm_product_formula_polynomial_system_degree_bounds z B M M₀ ≠ 0
  small : bounded_height_framework.negation_vector (norm_product_formula_polynomial_system_degree_bounds z B M M₀) ≤ (grand_bound_to_the_eighth N q d t u : ℝ) * J
end Field

def main_theorem_statement_polynomial_system_degree_bounds (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_infinite_place : InfinitePlace F → Fin q) (main_upper_bound_expression : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, matrix_row_vector_product B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finite_place_log_sum_height_and_lattice_definitions T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (matrix_row_vector_product B (h_infinite_place w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (matrix_row_vector_product B (main_upper_bound_expression v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_log_sum_minus_one T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
        1) < degree_weight_finsupp ξ →
    ∃ (z : case_sum_type N q d (squared_growth_rate_bound N t) → 𝓞 F) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), stein_condition_structure N q d t u B h_lift_growth_bound M M₀ pair_element j₁ j₂ c' h' ((cF N q d t u :
          ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B) J z

def degree_and_cardinality_bounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (case_sum_type N q d (squared_growth_rate_bound N t)) ≤ grand_bound_to_the_eighth N q d t u ∧ Fintype.card (variable_sum_type N q d (squared_growth_rate_bound N
        t)) ≤ grand_bound_to_the_eighth N q d t u ∧
    d + 1 ≤ grand_bound_to_the_eighth N q d t u ∧ power_of_four_bound N q t + 1 ≤ grand_bound_to_the_eighth N q d t u ∧ (∀ j ≤ d, recursive_sequence_step N q d t u j ≤ grand_bound_to_the_eighth N q d
        t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ :
        ℤ) (pair_element : ℕ)
      (j₁ j₂ : Fin N) (x : variable_sum_type N q d (squared_growth_rate_bound N t)),
      (multivariable_poly_construction N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂ x).totalDegree ≤ grand_bound_to_the_eighth N q d t u

def discriminant_log_bound_height_and_lattice_definitions_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ discriminant_log_bound_height_and_lattice_definitions_3 B

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
