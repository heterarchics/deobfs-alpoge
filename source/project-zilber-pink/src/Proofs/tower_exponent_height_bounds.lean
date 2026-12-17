import Proofs.iterated_growth_computability
import Proofs.minkowski_approximation
import Proofs.ramsey_complexity_bounds
import Proofs.diophantine_complexity_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure
open E height_bound_framework height_bound_framework.witt_approximation_core
def tower_exponent_bound_main_estimates_and_descent (n : ℕ) : ℕ := 12000 * n * (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) ^ 2
def tower_height_bound_main_estimates_and_descent (n m : ℕ) : ℕ := (200 * m ^ 3) ^ tower_exponent_bound_main_estimates_and_descent n
def auxiliary_bound_n_a_k (n a k : ℕ) : ℕ := tower_height_bound_main_estimates_and_descent n (2 * k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * k ^ 4))
def aux_bound_F (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (adelic_transcendence_setup.tower_exponent_fn a a n k) + 1) * adelic_transcendence_setup.tower_exponent_fn a a n k
def auxiliary_sequence_bound_tower_exponent_height_bounds (n a : ℕ) : ℕ → ℕ := explicit_growth_bound (flat_sequence.aux_func_b (aux_bound_F n (auxiliary_bound_n_a_k n)) (3 * a))
def aux_threshold (q t : ℕ) : ℕ := half_power_of_two q (s_q_t_bound (shifted_composite_expr q) q t) + 1
def aux_max_bound (q t : ℕ) : ℕ := max (q_t_bound q t ^ 2 + 11) (aux_threshold q t)
def aux_composite_bound (q t : ℕ) : ℕ := complex_structure_matrix.parametrized_bound_via_composite_expressions (auxiliary_sequence_bound_tower_exponent_height_bounds (aux_threshold q t) (aux_max_bound q t)) q t
def specialized_bound_t (t : ℕ) : ℕ := aux_composite_bound 3 (t + 1)
def specialized_threshold_t (t : ℕ) : ℕ := tower_exponent_bound_main_estimates_and_descent (aux_threshold 3 (t + 1))
def final_bound_with_factorial (t : ℕ) : ℕ := 9 * specialized_bound_t t * (specialized_threshold_t t).factorial
end bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure
open NumberField Module
def threshold_time (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := C * ((1 + Real.log (finrank ℚ F)) ^ E + normalized_log_discriminant_algebraic_number_theory_minkowski F)
def height_upper_bound_with_error_term (ε : ℝ) (E C : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  diophantine_approximation_height_bounds.ht x ≤ (1 + ε) * diophantine_approximation_height_bounds.normalized_varying_places_height x + threshold_time E C F
def diophantine_approximation_bound_algebraic_number_theory_minkowski (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + threshold_time E C F ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * diophantine_approximation_height_bounds.ht ((a : F) / b) ≤ valuation_sum_over_height_one_spectrum q G a b
def parametric_property_implication (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → threshold_time E (B k) F ≤ J → P F ι κ n s k (B k) J
def single_type_ramsey_bound (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : problem_data) (J : ℝ), T.problem_valid → rules_have_short_pl T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → threshold_time E (B T.k) F ≤ J → main_approximation_property_algebraic_number_theory_minkowski_3 F T (B T.k) J

theorem error_term_basic_properties (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F ∧
    (∀ C C' : ℕ, C ≤ C' → threshold_time E C F ≤ threshold_time E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ threshold_time E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ threshold_time E C F) ∧
    ∀ C : ℕ, 0 ≤ threshold_time E C F := by
  have hD : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ threshold_time E C F := fun C c h => by
    rw [threshold_time]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold threshold_time
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold threshold_time
    positivity

end bounded_height_framework.algebraic_number_theory_minkowski.paired_relation_structure
