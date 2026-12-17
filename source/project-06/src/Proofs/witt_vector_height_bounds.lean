import Proofs.witt_vector_height
import Proofs.height_bound_substitution

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

def witt_poly_map_commutes_witt_vector_height_bounds_3 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (constraint_system_algebraic_number_theory_minkowski r K G s₀ n₀ M i) = constraint_system_algebraic_number_theory_minkowski r K (map f G) (f s₀) (f n₀) (f M) i

def multivariate_poly_coeff_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, log_house (G.coeff c) ≤ o) → r * log_house s₀ ≤ o → log_house n₀ ≤ o → log_house M ≤ o →
    ∀ i, (constraint_system_algebraic_number_theory_minkowski r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, log_house ((constraint_system_algebraic_number_theory_minkowski r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def height_log_max_one_inequalities : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), log_house (x * y) ≤ log_house x + log_house y ∧ local_height_weight x ≤ log_house x

def witt_vector_unit_coeff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → witt_vector_over_Zp p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z (map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X a ^ E)) ≠ 0

def bezout_coefficient_bound_witt_vector_height_bounds_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (shifted_polynomial_algebraic_number_theory_minkowski j G) ≠ 0 → 0 ≤ B →
    (∀ i, log_house ((shifted_polynomial_algebraic_number_theory_minkowski j G).coeff i) ≤ B) →
    ∃ (h_delta_3 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_delta_3 ≠ 0 ∧
      u * dehomogenize_mvpoly (shifted_polynomial_algebraic_number_theory_minkowski j G) + w * Polynomial.derivative (dehomogenize_mvpoly (shifted_polynomial_algebraic_number_theory_minkowski j G)) = Polynomial.C h_delta_3 ∧
      log_house h_delta_3 ≤ 8 * q ^ 2 * (B + 1)

def eval_map_commute : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_over_Zp p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (h_delta_3 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * dehomogenize_mvpoly G + w * Polynomial.derivative (dehomogenize_mvpoly G) = Polynomial.C h_delta_3 → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ h_delta_3) → ∃ θ : Fin q → witt_vector_over_Zp p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = product_linear_factors_witt_vector_height_bounds_3 (σ (eval ![0, 1] G)) θ

def auxiliary_index_function_composition (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  composite_bound_height_bound_framework_4 s (coeff_lift_surjective (s_q_t_bound s q n)) (kf (s_q_t_bound s q n)) 1 q n

def auxiliary_polynomial_bound_expression (B : ℕ → ℕ) (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + q_t_bound q n) ^ 5 * (3 * bound_q_s_l_m q s (s_q_t_bound s q n) (coeff_lift_surjective (s_q_t_bound s q n)) + 9 + B (auxiliary_index_function_composition s coeff_lift_surjective kf q n)) +
    B (auxiliary_index_function_composition s coeff_lift_surjective kf q n)

def main_quantitative_bound_statement : Prop :=
  main_proposal → main_existence_statement_witt_vector_height_bounds_3 → properties_algebraic_number_theory_minkowski → ∀ (B : ℕ → ℕ) (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    uniform_existence_property q s coeff_lift_surjective kf → nonzero_reduction_uniform_bound B → diophantine_approximation_bound_algebraic_number_theory_minkowski q (1 / (n + 1)) (auxiliary_polynomial_bound_expression B s coeff_lift_surjective kf q n)

def hypothesis_chain_witt_vector_height_bounds_3 : Prop :=
  witt_poly_map_commutes_witt_vector_height_bounds_3 → multivariate_poly_coeff_bounds → height_log_max_one_inequalities → witt_vector_unit_coeff → bezout_coefficient_bound_witt_vector_height_bounds_3 → eval_map_commute → main_quantitative_bound_statement

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
