import Proofs.minkowski_approximation
import Proofs.diophantine_complexity_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open E

def tower_exponent_bound_main_estimates_and_descent (n : ℕ) : ℕ := 12000 * n * (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) ^ 2
def tower_height_bound_main_estimates_and_descent (n m : ℕ) : ℕ := (200 * m ^ 3) ^ tower_exponent_bound_main_estimates_and_descent n
def auxiliary_bound_n_a_k (n a k : ℕ) : ℕ := tower_height_bound_main_estimates_and_descent n (2 * k * pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a (20 * k ^ 4))
def aux_bound_F (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (adelic_transcendence_setup.tower_exponent_fn a a n k) + 1) * adelic_transcendence_setup.tower_exponent_fn a a n k
theorem tower_exponent_bound_injective : Function.Injective tower_exponent_bound_main_estimates_and_descent :=
  (strictMono_nat_of_lt_succ fun n => by
    have h : E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530 ≤ E.main_result_estimates.exponent_bound_formula_main_result_estimates (n + 1) * 530 := by
      unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates threshold_max_approximation_framework
      omega
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h 2)
      (pow_pos (by unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates; omega) 2)).injective

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open NumberField Module

def step_three (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  max (C * (1 + Real.log (finrank ℚ F)) ^ E) (m3_bound_coefficient (Function.invFun tower_exponent_bound_main_estimates_and_descent E) F)

theorem threshold_bound_le_iff {n C : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} : step_three (tower_exponent_bound_main_estimates_and_descent n) C F ≤ J ↔
    C * (1 + Real.log (finrank ℚ F)) ^ tower_exponent_bound_main_estimates_and_descent n ≤ J ∧ m3_bound_coefficient n F ≤ J := by
  rw [step_three, Function.leftInverse_invFun tower_exponent_bound_injective n, max_le_iff]

def single_type_ramsey_bound (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : problem_data) (J : ℝ), T.problem_valid → rules_have_short_pl T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → step_three E (B T.k) F ≤ J → main_approximation_property_algebraic_number_theory_minkowski_3 F T (B T.k) J

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
