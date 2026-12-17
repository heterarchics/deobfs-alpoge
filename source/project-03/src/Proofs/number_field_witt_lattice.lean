module
public import Proofs.diophantine_parameter_defs
public import Proofs.index_type_convenience

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework

def witt_vector_nullspace_submodule (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (m k : ℕ) (ρ : variable_type_height_and_lattice_definitions N q d → MvPolynomial (index_type_injections N q d) R)
    (τ : index_type_injections N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => m) :=
  null (ι := index_type_injections N q d × Fin d) (κ := variable_type_height_and_lattice_definitions N q d × Fin d) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, map_stab p _ _ (X (select_variable_index j, i))) ^ g j)

def main_existence_proposition_height_and_lattice_definitions : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], scaled_k_pow8 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N),
    pair_element ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (∏ i, X (index_type_injections.constant_1, i) ^ quadruple_a_plus_eight_b_plus_five N q d t * X (index_type_injections.g, i) ^ power_plus_linear_term N q d t * X (index_type_injections.var_four, i) ^ ex i) ∈
      witt_vector_nullspace_submodule p N q d σ (scaled_square_minus_one N q t + 1) (scaled_k_pow8 N q d t u)
        (polynomial_system_equations R B h_lift_growth_bound M M₀ pair_element j₁ j₂ (d_n_times_sum_squared_plus_one N q d t) (difference_times_scaled_square N q t) (count_bound_formula N q t)) (def_height_map N q d t c h') (def_weight_sequence N q d t u h')
        (shifted_sequence N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def product_of_norms {N q d : ℕ} (z : index_type_injections N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z index_type_injections.constant_1) * Algebra.norm ℤ (z index_type_injections.g) * Algebra.norm ℤ (z index_type_injections.var_four) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure auxiliary_structure_height_and_lattice_definitions_2 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ)
    (pair_element : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : index_type_injections N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (polynomial_system_equations (𝓞 F) B h_lift_growth_bound M M₀ pair_element j₁ j₂ (d_n_times_sum_squared_plus_one N q d t) (difference_times_scaled_square N q t) (count_bound_formula N q t) x) = 0
  coeff : ∀ x a, height_bound_monomial_system.log_house ((polynomial_system_equations (𝓞 F) B h_lift_growth_bound M M₀ pair_element j₁ j₂ (d_n_times_sum_squared_plus_one N q d t) (difference_times_scaled_square N q t) (count_bound_formula N q t) x).coeff a) ≤ o
  size : ∀ l, height_bound_monomial_system.log_house (z l) ≤ def_height_map N q d t c h' l * J
  weight : ∀ l, def_height_map N q d t c h' l ≤ scaled_k_pow8 N q d t u
  tuple_x : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  discriminant_valuation_bound_lex_gamma_valuation_homomorphism : pair_element ≤ d
  nonsingular_implies_nonzero_entry : j₁ ≠ j₂
  index_to_variable : ∀ j ≤ d, negation_vector (Algebra.norm ℤ (z (select_variable_index j))) ≤ (scaled_k_pow8 N q d t u : ℝ) * J ∧ 0 ≤ def_weight_sequence N q d t u h' j ∧
    def_weight_sequence N q d t u h' j + 1 / (scaled_k_pow8 N q d t u : ℝ) ≤ shifted_sequence N q d t u j * (negation_vector (Algebra.norm ℤ (z (select_variable_index j))) / J)
  ne : product_of_norms z B M M₀ ≠ 0
  small : negation_vector (product_of_norms z B M M₀) ≤ (scaled_k_pow8 N q d t u : ℝ) * J
end Field

def main_number_field_proposition (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_infinite_place : InfinitePlace F → Fin q) (main_upper_bound_expression : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (matrix_row_vector_product B (h_infinite_place w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (matrix_row_vector_product B (main_upper_bound_expression v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * conductor_discriminant_bound_height_and_lattice_definitions T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < degree_weight_finsupp ξ →
    ∃ (z : index_type_injections N q d → 𝓞 F) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), auxiliary_structure_height_and_lattice_definitions_2 N q d t u B h_lift_growth_bound M M₀ pair_element j₁ j₂ c' h' ((cF N q d t u : ℝ) * conductor_discriminant_bound_height_and_lattice_definitions T B) J z

def degree_bound_conditions : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (index_type_injections N q d) ≤ scaled_k_pow8 N q d t u ∧ Fintype.card (variable_type_height_and_lattice_definitions N q d) ≤ scaled_k_pow8 N q d t u ∧
    d + 1 ≤ scaled_k_pow8 N q d t u ∧ scaled_square_minus_one N q t + 1 ≤ scaled_k_pow8 N q d t u ∧ (∀ j ≤ d, shifted_sequence N q d t u j ≤ scaled_k_pow8 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ)
      (j₁ j₂ : Fin N) (x : variable_type_height_and_lattice_definitions N q d),
      (polynomial_system_equations R B h_lift_growth_bound M M₀ pair_element j₁ j₂ (d_n_times_sum_squared_plus_one N q d t) (difference_times_scaled_square N q t) (count_bound_formula N q t) x).totalDegree ≤ scaled_k_pow8 N q d t u

def discriminant_bound_height_and_lattice_definitions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (T : Finset (FinitePlace F))
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ conductor_discriminant_bound_height_and_lattice_definitions T B

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
