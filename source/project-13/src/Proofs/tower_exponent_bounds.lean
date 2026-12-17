import Proofs.witt_vector_degree_bound
import Proofs.minkowski_approximation
import Proofs.diophantine_expression
import Proofs.diophantine_complexity_bounds
import Proofs.main_result_estimates

namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open E height_bound_framework height_bound_framework.witt_approximation_core
def tower_exponent_bound_main_estimates_and_descent (n : ℕ) : ℕ := 12000 * n * (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) ^ 2
def tower_height_bound_main_estimates_and_descent (n m : ℕ) : ℕ := (200 * m ^ 3) ^ tower_exponent_bound_main_estimates_and_descent n
def auxiliary_bound_n_a_k (n a k : ℕ) : ℕ := tower_height_bound_main_estimates_and_descent n (2 * k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * k ^ 4))
def aux_bound_F (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (adelic_transcendence_setup.exponent_bound_formula_diophantine_complexity_bounds a a n k) + 1) * adelic_transcendence_setup.exponent_bound_formula_diophantine_complexity_bounds a a n k
def auxiliary_nat_function_param_n_a (n a : ℕ) : ℕ → ℕ := growth_bound_formula_algebraic_number_theory_minkowski
    (tower_data_probabilistic_independence_bounds.diophantine_expression (aux_bound_F n (auxiliary_bound_n_a_k n)) (3 * a))
def aux_threshold (q t : ℕ) : ℕ := power_of_4_minus_one q (s_q_t_bound (shifted_composite_expr q) q t) + 1
def aux_max_bound (q t : ℕ) : ℕ := max (q_t_bound q t ^ 2 + 11) (aux_threshold q t)
def composed_nat_value_q_t (q t : ℕ) : ℕ := witt_vector_height_bounds.def_witt_vector_height_bounds_3
    (auxiliary_nat_function_param_n_a (aux_threshold q t) (aux_max_bound q t)) q t
def specialized_nat_value (t : ℕ) : ℕ := composed_nat_value_q_t 3 (t + 1)
def specialized_threshold_t (t : ℕ) : ℕ := tower_exponent_bound_main_estimates_and_descent (aux_threshold 3 (t + 1))
def nine_times_n_times_factorial_bound (t : ℕ) : ℕ := 9 * specialized_nat_value t * (specialized_threshold_t t).factorial
end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open NumberField Module
def step_three (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + normalized_log_discriminant_algebraic_number_theory_minkowski F)
def height_approximation_property_statement (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  diophantine_approximation_height_bounds.ht x ≤ (1 + ε) * diophantine_approximation_height_bounds.normalized_varying_places_height x + step_three E C F
def homogeneous_polynomial_height_bound_tower_exponent_height_bounds_3 (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + step_three E C F ≤
        diophantine_approximation_height_bounds.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * diophantine_approximation_height_bounds.ht ((a : F) / b) ≤ valuation_sum_height q G a b
def parametric_property_universal (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → step_three E (B k) F ≤ J → P F ι κ n s k (B k) J
def structured_object_property (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : problem_data) (J : ℝ), T.problem_valid → rules_have_short_pl T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → step_three E (B T.k) F ≤ J → main_existence_statement_algebraic_number_theory_minkowski_4 F T (B T.k) J

theorem error_bound_basic_properties (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F ∧
    (∀ C C' : ℕ, C ≤ C' → step_three E C F ≤ step_three E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ step_three E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ step_three E C F) ∧
    ∀ C : ℕ, 0 ≤ step_three E C F := by
  have hD : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤
      step_three E C F := fun C c h => by
    rw [step_three]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold step_three
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold step_three
    positivity

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
