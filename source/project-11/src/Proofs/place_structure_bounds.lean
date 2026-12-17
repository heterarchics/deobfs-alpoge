import Proofs.stein_submodule_degree_bounds
import Proofs.number_field_approximation_2
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework

def auxiliary_real_expression_def {N : ℕ} (q t : ℕ) (c : Fin N → ℝ) : ℝ := scaled_offset N q t * ∑ i, c i + N * offset_bound_height_and_lattice_definitions N q

section Field
variable {F : Type} [Field F] [NumberField F]

structure infinite_place_structure_polynomial_system_degree_bounds (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_infinite_place : InfinitePlace F
    → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ) (num : InfinitePlace
        F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  h_log_house_bound_8 : ∀ b i, height_bound_monomial_system.log_house (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  log_house_bound_5 : ∀ ρ, height_bound_monomial_system.log_house (ε ρ) ≤ (2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * J
  log_house_bound_13 : height_bound_monomial_system.log_house θ ≤ 2 * quadratic_form_height_and_lattice_definitions N q d t * J
  log_house_bound_7 : ∀ w i b, height_bound_monomial_system.log_house (ε (num w) * ∑ j, B (h_infinite_place w) i j * y b j) ≤
    (2 * quadratic_form_height_and_lattice_definitions N q d t + c w i + 1 / (2 * linear_in_d_bound N q d t)) * J
  log_house_bound_10 : ∀ w, height_bound_monomial_system.log_house (ε (num w) * θ) ≤ (3 * quadratic_form_height_and_lattice_definitions N q d t - auxiliary_real_expression_def q t (c w) + 1 / (2 * linear_in_d_bound N q d
      t)) * J
  h_log_house_bound_2 : height_bound_monomial_system.log_house ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) ≤
    ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J
  seminorm_nonvanishing : (∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ ≠ 0
  height_expr : ((d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + quadratic_form_height_and_lattice_definitions N q d t) -
      scaled_offset N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * offset_bound_height_and_lattice_definitions N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) : ℝ)|

structure finite_place_structure_polynomial_system_degree_bounds (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (T : Finset
    (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F) (y' : index_type_q_r N q (squared_growth_rate_bound N t) × Fin N × Fin (N - 1) → 𝓞 F)
    (A : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F) (M : ℤ) : Prop where
  m_ne_zero : M ≠ 0
  negation_vector_le_2 : bounded_height_framework.negation_vector M ≤ o
  unit_val_ne_zero : ∀ g, u g ≠ 0
  matrix_eq_relation : ∀ g i b, (M : 𝓞 F) ^ squared_growth_rate_bound N t * ∑ j, B g.1 i j * y b j = u g ^ (g.2 i : ℕ) * y' (g, i, b)
  sum_product_eq : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, u g' ^ sum_adjusted_bound N q t g' = (M : 𝓞 F) ^ triple_product_height_and_lattice_definitions N q t
  h_log_house_bound_12 : ∀ g, height_bound_monomial_system.log_house (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  log_house_bound_2 : ∀ x, height_bound_monomial_system.log_house (y' x) ≤ bound_expression_d N q d t * J
  log_house_bound_11 : ∀ g, height_bound_monomial_system.log_house (A g) ≤ bound_expression_d N q d t * J
  power_param : scaled_offset N q t * finite_place_log_sum_minus_one T a - scaled_offset N q t * d * J / (4 * ((t : ℝ) +
      1)) - 6 * d * N * offset_bound_height_and_lattice_definitions N q * J ≤
    ∑ g, (sum_adjusted_bound N q t g : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure local_element_structure (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N) (pair_element
    : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  nonsingular_implies_nonzero_entry : j₁ ≠ j₂
  discriminant_valuation_bound_lex_gamma_valuation_homomorphism : pair_element ≤ d
  m_zero_neq : M₀ ≠ 0
  negation_le : bounded_height_framework.negation_vector M₀ ≤ o
  bounded_homogeneous_vanishing : (M₀ : 𝓞 F) * eval_weighted_map y j₁ = g * a
  cross_annihilation_identity : (M₀ : 𝓞 F) * (eval_weighted_map y j₂ + (pair_element : 𝓞 F) * eval_weighted_map y j₁) = g * cc
  ideal_contains_constant_nonzero : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  g_nonzero : g ≠ 0
  cc_ne_zero : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  log_house_bound_8 : height_bound_monomial_system.log_house a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  log_house_bound_4 : height_bound_monomial_system.log_house cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  log_house_bound_9 : height_bound_monomial_system.log_house g ≤ N * J
  log_house_bound_3 : height_bound_monomial_system.log_house s₀ ≤ bound_expression_d N q d t * J
  log_house_le_bound : height_bound_monomial_system.log_house t₀ ≤ bound_expression_d N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def infinite_place_existence_statement (nat_seq_to_real_seq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (h_infinite_place : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c
      w i) →
    (∀ w i b, w (matrix_row_vector_product B (h_infinite_place w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (nat_seq_to_real_seq N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F), infinite_place_structure_polynomial_system_degree_bounds N q d t B h_infinite_place y c J
        num ε θ

def finite_place_construction_property (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (main_upper_bound_expression : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, matrix_row_vector_product B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finite_place_log_sum_height_and_lattice_definitions T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (matrix_row_vector_product B (main_upper_bound_expression v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, height_bound_monomial_system.log_house (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J →
    ∃ (psi_alpha : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F) (y' : index_type_q_r N q (squared_growth_rate_bound N t) × Fin N × Fin (N - 1) → 𝓞 F)
      (A : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F) (M : ℤ),
      finite_place_structure_polynomial_system_degree_bounds N q d t B T a y ((cN N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B) J psi_alpha y' A M

def finite_place_existence_statement (countable_polynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, height_bound_monomial_system.log_house (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (countable_polynomial N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
      1) < degree_weight_finsupp ξ →
    ∃ (j₁ j₂ : Fin N) (pair_element : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      local_element_structure N q d t u y ((countable_polynomial N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B) J j₁ j₂ pair_element M₀ a cc g s₀ t₀ h'

def base_case_bound_statement : Prop :=
  ∀ (N q d t u : ℕ) (S E choice_fn h_eps x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + quadratic_form_height_and_lattice_definitions N q d t) - scaled_offset N q t * S - d * N * offset_bound_height_and_lattice_definitions N q -
        d) * J ≤ choice_fn →
    scaled_offset N q t * E - scaled_offset N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * offset_bound_height_and_lattice_definitions N q * J ≤ h_eps →
    choice_fn + h_eps ≤ x →
    0 ≤ recursive_real_sequence_polynomial_system_degree_bounds N q d t u 0 0 ∧ recursive_real_sequence_polynomial_system_degree_bounds N q d t u 0 0 + 1 / (grand_bound_to_the_eighth N q d t u :
        ℝ) ≤ recursive_sequence_step N q d t u 0 * (x / J)

def inductive_step_bound_statement : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) -
      1) * h' → h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ recursive_real_sequence_polynomial_system_degree_bounds N q d t u h' j ∧ recursive_real_sequence_polynomial_system_degree_bounds N q d t u h' j + 1 / (grand_bound_to_the_eighth N q d t u :
          ℝ) ≤ recursive_sequence_step N q d t u j * (x / J)

def total_degree_bound_polynomial_system_degree_bounds (nat_seq_to_real_seq cN countable_polynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (triple_product_height_and_lattice_definitions N q t + squared_growth_rate_bound N t + linear_in_d_bound N q d t * d + d + 4) * (nat_seq_to_real_seq N q d t u + cN N q d t u + countable_polynomial N q d t u
      + 1)

def diophantine_approximation_prop_polynomial_system_degree_bounds : Prop :=
  ∀ nat_seq_to_real_seq cN countable_polynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, infinite_place_existence_statement nat_seq_to_real_seq → finite_place_construction_property cN → finite_place_existence_statement countable_polynomial → base_case_bound_statement →
      inductive_step_bound_statement →
    norm_height_bound_polynomial_system_degree_bounds → main_theorem_statement_polynomial_system_degree_bounds (total_degree_bound_polynomial_system_degree_bounds nat_seq_to_real_seq cN countable_polynomial)

def dimension_bound_N_d (N d : ℕ) : ℕ := 16 * (d + 1) ^ 2 + (d + 1) * N ^ 2 + (d + 1) * N + 2 * N + d + 3

def scaled_bound_N_q_d_t (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (linear_in_d_bound N q d t + 1) * dimension_bound_N_d N d

def degree_bound_formula_witt_vector_filtration_2 (N q d t _u : ℕ) : ℕ :=
  error_bound_coefficient d * (2 + scaled_power_bound_height_and_lattice_definitions N q t * d + (d + 2) * triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t + triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions
      N q t * d +
    scaled_power_bound_height_and_lattice_definitions N q t + squared_growth_rate_bound N t * scaled_power_bound_height_and_lattice_definitions N q t * d + squared_growth_rate_bound N t * d) + N + 1

def factorial_bound_N_q_d_t_u (N q d t u : ℕ) : ℕ := 2 * N.factorial + 64 * (d + 1) ^ 3 * (u + 1) * N

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
