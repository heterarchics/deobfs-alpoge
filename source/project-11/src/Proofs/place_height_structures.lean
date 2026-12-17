import Proofs.witt_vector_polynomial_3
import Proofs.place_structure_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework

section Field
variable {F : Type} [Field F] [NumberField F]

structure infinite_place_height_structure (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (h_infinite_place : InfinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ)
    (num : InfinitePlace F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  h_log_house_bound_8 : ∀ b i, height_bound_monomial_system.log_house (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  log_house_bound_5 : ∀ ρ, height_bound_monomial_system.log_house (ε ρ) ≤ (2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * scaled_product_param N q d t)) * J
  log_house_bound_13 : height_bound_monomial_system.log_house θ ≤ 2 * quadratic_form_height_and_lattice_definitions N q d t * J
  log_house_bound_7 : ∀ w i b, height_bound_monomial_system.log_house (ε (num w) * ∑ j, B (h_infinite_place w) i j * y b j) ≤
    (2 * quadratic_form_height_and_lattice_definitions N q d t + c w i + 1 / (2 * scaled_product_param N q d t)) * J
  log_house_bound_10 : ∀ w, height_bound_monomial_system.log_house (ε (num w) * θ) ≤ (3 * quadratic_form_height_and_lattice_definitions N q d t - auxiliary_real_expression_def q t
      (c w) + 1 / (2 * scaled_product_param N q d t)) * J
  h_log_house_bound_2 : height_bound_monomial_system.log_house ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) ≤
    ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * scaled_product_param N q d t)) * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J
  seminorm_nonvanishing : (∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ ≠ 0
  height_expr : ((d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + quadratic_form_height_and_lattice_definitions N q d t) -
      scaled_offset N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * offset_bound_height_and_lattice_definitions N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) : ℝ)|

structure finite_place_height_structure (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F)
    (A : Fin q → 𝓞 F) (M : ℤ) : Prop where
  m_ne_zero : M ≠ 0
  negation_vector_le_2 : bounded_height_framework.negation_vector M ≤ o
  unit_val_ne_zero : ∀ g, u g ≠ 0
  matrix_eq_relation : ∀ f i b, (M : 𝓞 F) ^ linear_in_derived_param N q t * ∑ j, B f i j * y b j = u (f, i) ^ linear_in_derived_param N q t * y' (f, i, b)
  sum_product_eq : ∑ f, A f * ∏ f' ∈ Finset.univ.erase f, ∏ i, u (f', i) ^ diff_times_count N q t = (M : 𝓞 F) ^ count_times_N_times_f N q t
  h_log_house_bound_12 : ∀ g, height_bound_monomial_system.log_house (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  log_house_bound_2 : ∀ x, height_bound_monomial_system.log_house (y' x) ≤ composite_bound_expression_witt_vector_filtration_2 N q d t * J
  log_house_bound_11 : ∀ g, height_bound_monomial_system.log_house (A g) ≤ composite_bound_expression_witt_vector_filtration_2 N q d t * J
  power_param : scaled_offset N q t * finite_place_log_sum_minus_one T a - scaled_offset N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * offset_bound_height_and_lattice_definitions
      N q * J ≤
    ∑ g, (diff_times_count N q t : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure auxiliary_element_height_structure (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N)
    (pair_element : ℕ)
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
  log_house_bound_3 : height_bound_monomial_system.log_house s₀ ≤ composite_bound_expression_witt_vector_filtration_2 N q d t * J
  log_house_le_bound : height_bound_monomial_system.log_house t₀ ≤ composite_bound_expression_witt_vector_filtration_2 N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def infinite_place_bound_exists_witt_vector_filtration_2 (nat_seq_to_real_seq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (h_infinite_place : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) →
      (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ w i b, w (matrix_row_vector_product B (h_infinite_place w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (nat_seq_to_real_seq N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F),
        infinite_place_height_structure N q d t B h_infinite_place y c J num ε θ

def finite_place_bound_exists (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    (eight_N_f_t_plus_one N q t : ℝ) * Real.log (product_abs_norms_finite_places T) ≤ J →
    ∃ (psi_alpha : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F)
      (A : Fin q → 𝓞 F) (M : ℤ),
      finite_place_height_structure N q d t B T a y ((cN N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B) J psi_alpha y' A M

def auxiliary_element_exists (countable_polynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, height_bound_monomial_system.log_house (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (countable_polynomial N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      J / ((u : ℝ) + 1) < degree_weight_finsupp ξ →
    ∃ (j₁ j₂ : Fin N) (pair_element : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      auxiliary_element_height_structure N q d t u y ((countable_polynomial N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B) J j₁ j₂ pair_element M₀ a cc g s₀ t₀ h'

def first_stage_bound_condition : Prop :=
  ∀ (N q d t u : ℕ) (S E choice_fn h_eps x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + quadratic_form_height_and_lattice_definitions N q d t) - scaled_offset N q t * S - d * N * offset_bound_height_and_lattice_definitions N
        q - d) * J ≤ choice_fn →
    scaled_offset N q t * E - scaled_offset N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * offset_bound_height_and_lattice_definitions N q * J ≤ h_eps →
    choice_fn + h_eps ≤ x →
    0 ≤ weighted_sum_sequence N q d t u 0 0 ∧ weighted_sum_sequence N q d t u 0 0 + 1 / (grand_bound_to_the_eight N q d t u : ℝ) ≤ secondary_sequence_with_step N q d t u 0 * (x / J)

def second_stage_bound_condition : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h' →
      h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ weighted_sum_sequence N q d t u h' j ∧ weighted_sum_sequence N q d t u h' j + 1 / (grand_bound_to_the_eight N q d t u : ℝ) ≤
          secondary_sequence_with_step N q d t u j * (x / J)

def combined_exponent_bound_witt_vector_filtration_2 (nat_seq_to_real_seq cN countable_polynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (count_times_N_times_f N q t + linear_in_derived_param N q t + scaled_product_param N q d t * d + d + 4) * (nat_seq_to_real_seq N q d t u + cN N q d t u + countable_polynomial N q d t u + 1)

def main_existence_proposition_witt_vector_filtration_2 : Prop :=
  ∀ nat_seq_to_real_seq cN countable_polynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, infinite_place_bound_exists_witt_vector_filtration_2 nat_seq_to_real_seq → finite_place_bound_exists cN → auxiliary_element_exists countable_polynomial → first_stage_bound_condition → second_stage_bound_condition →
    norm_height_bound_polynomial_system_degree_bounds → define_reduction_predicate (combined_exponent_bound_witt_vector_filtration_2 nat_seq_to_real_seq cN countable_polynomial)

def bound_expression_witt_vector_filtration_2 (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (scaled_product_param N q d t + 1) * dimension_bound_N_d N d

def degree_bound_formula_witt_vector_filtration_2 (N q d t _u : ℕ) : ℕ :=
  error_bound_coefficient d * (2 + q_times_N N q t * d + (d + 2) * count_times_N_times_f N q t * q_times_N N q t + count_times_N_times_f N q t * q_times_N N
      q t * d +
    q_times_N N q t + linear_in_derived_param N q t * q_times_N N q t * d + linear_in_derived_param N q t * d) + N + 1

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
