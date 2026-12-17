module
public import Proofs.height_lower_bound_framework

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system

def over_product_case : Prop :=
  ∀ q s l m κ d r k : ℕ, main_existence_property_height_bound_framework_4 q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : WittVectorDataStructure p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d q, ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i, X (move_type.index_zero_index_type_constructors_3, i) ^ e i) ∈
        null_submodule_with_weights p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k (L.obstruction_set r (bound_q_m q m)) τ (weight_function_diophantine_complexity_bounds d q r s l m κ τ)
          (power_sum_coefficient_sequence d q s l m κ) (d + 1)


def dehomogenize_mvpoly {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def dehomogenize_homogeneous_coefficients : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (eval_two_var_poly G 0 1) →
    ∀ (h_delta_8 : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (u w : Polynomial (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))), IsUnit h_delta_8 →
      u * dehomogenize_mvpoly G + w * Polynomial.derivative (dehomogenize_mvpoly G) = Polynomial.C h_delta_8 →
      ∃ θ : Fin q → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (eval_two_var_poly G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure auxiliary_structure_height_bound_framework_4 (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : move_type r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (constraint_vector (𝓞 F) r K' G s₀ n₀ M i) = 0
  double_variable_polynomial_map : G.IsHomogeneous q
  coeff : ∀ i, log_house (G.coeff i) ≤ o
  affine_ratio_map : ∃ (h_delta_8 : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = eval_two_var_poly G 0 1 * h_delta_8 ∧
    u * dehomogenize_mvpoly G + w * Polynomial.derivative (dehomogenize_mvpoly G) = Polynomial.C h_delta_8
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z move_type.index_zero_index_type_constructors_3 ≠ 0
  const : r * negation_vector s₀ ≤ o ∧ negation_vector n₀ ≤ o ∧ negation_vector M ≤ o ∧ log_house Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : log_house (z move_type.index_zero_index_type_constructors_3) ≤ h + o ∧ log_house (z move_type.index_one_index_type_constructors_3) ≤ h + o
  norm_a : d * (h - o) ≤ negation_vector (Algebra.norm ℤ (z move_type.index_zero_index_type_constructors_3))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : log_house (z move_type.beta) ≤ (q * h - A + o) / r
  core : log_house (z move_type.index_type_constructor) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ negation_vector (Algebra.norm ℤ (z move_type.lead))
  all : ∀ x, log_house (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

def number_field_generator_property (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, log_house (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → eval_two_var_poly G a b ≠ 0 →
      cF d q r * (discr_log_bound_height_bound_monomial_system F + B) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : move_type r → 𝓞 F),
        diophantine_approximation_height_bounds.ht ((a : F) / b) ≤ h ∧
        auxiliary_structure_height_bound_framework_4 d q r K' G' s₀ n₀ M Δ h (cF d q r * (discr_log_bound_height_bound_monomial_system F + B)) A (height_sum_def q G a b) z

end bounded_height_framework.height_bound_framework
