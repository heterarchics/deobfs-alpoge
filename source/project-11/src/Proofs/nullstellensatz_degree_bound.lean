import Proofs.scaled_square_definitions
import Proofs.index_type_convenience

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial _root_.NumberField bounded_height_framework

def nullstellensatz_submodule_construction (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (m k : ℕ)
    (ρ : variable_type_height_and_lattice_definitions N q d → MvPolynomial (index_type_injections N q d) R)
    (τ : index_type_injections N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => m) :=
  null (ι := index_type_injections N q d × Fin d) (κ := variable_type_height_and_lattice_definitions N q d × Fin d) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, map_stab p _ _ (X (select_variable_index j, i))) ^ g j)

section Field
variable {F : Type} [Field F] [NumberField F]

def multiplicative_height_bound_polynomial_system_degree_bounds {N q d : ℕ} (z : index_type_injections N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z index_type_injections.constant_1) * Algebra.norm ℤ (z index_type_injections.g) * Algebra.norm ℤ (z index_type_injections.var_four) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

end Field

def degree_bound_hypothesis : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (index_type_injections N q d) ≤ grand_bound_to_the_eighth_power N q d t u ∧ Fintype.card (variable_type_height_and_lattice_definitions N q d) ≤ grand_bound_to_the_eighth_power N q d t u ∧
    d + 1 ≤ grand_bound_to_the_eighth_power N q d t u ∧ scaled_square_minus_one N q t + 1 ≤ grand_bound_to_the_eighth_power N q d t u ∧ (∀ j ≤ d, shifted_sequence N q d t u j ≤ grand_bound_to_the_eighth_power N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q)
      (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (x : variable_type_height_and_lattice_definitions N q d),
      (constraint_polynomials_polynomial_system_degree_bounds R B h_lift_growth_bound M M₀ pair_element j₁ j₂ (d_n_times_sum_squared_plus_one N q d t) (difference_times_scaled_square N q t) (sixteen_n_a_t_plus_one N q t) x).totalDegree ≤ grand_bound_to_the_eighth_power N q d t u

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
