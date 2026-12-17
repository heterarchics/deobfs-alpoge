module
public import Proofs.elliptic_curve_height_2

@[expose] public section

namespace valuation_height_bounds_4

open Filter Topology

def determinant_log_bound_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((evaluation_matrix_valuation_height_bounds_5 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(duplication_map A B)^[m] (v b)‖ +
          3 * j * C * log_height_bound_valuation_height_bounds_5_3 A B)

def conjunction_of_hypotheses_a_valuation_height_bounds_5 : Prop := duplication_log_bound_valuation_height_bounds_5_2 → duplication_gcd_divisibility → determinant_log_bound_valuation_height_bounds_5_3

def padic_val_sum_inequality : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ p : ℕ, p.Prime →
    ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ), j ≤ m → (∀ b, IsCoprime (v b 0) (v b 1)) →
      (evaluation_matrix_valuation_height_bounds_5 A B j v).det ≠ 0 →
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m *
            (padicValNat p (Int.gcd ((duplication_map A B)^[m] (v b) 0) ((duplication_map A B)^[m] (v b) 1)) : ℝ) -
          3 * j * (padicValInt p (4 * elliptic_curve_discriminant A B) : ℝ)) ≤
          (padicValInt p (evaluation_matrix_valuation_height_bounds_5 A B j v).det : ℝ)

def implies_padic_val_sum_inequality : Prop := duplication_gcd_divisibility → padic_val_sum_inequality

def main_implication_chain_valuation_height_bounds_5_6 : Prop :=
  canonical_height_convergence → doubling_proportional_to_map → duplication_gcd_divisibility → determinant_log_bound_valuation_height_bounds_5_3 → padic_val_sum_inequality → evaluation_matrix_nonsingular →
    determinant_divisibility_bound_valuation_height_bounds_5 → no_common_factor_at_bad_prime_valuation_height_bounds_5_2 → sum_log_primes_height_bound

def alternative_implication_chain_valuation_height_bounds_5_2 : Prop :=
  canonical_height_convergence → doubling_proportional_to_map → duplication_gcd_divisibility → duplication_log_bound_valuation_height_bounds_5_2 → height_naive_approximation_bound

theorem main_result_30 (hU : conjunction_of_hypotheses_a_valuation_height_bounds_5) (hL : implies_padic_val_sum_inequality)
    (hP : main_implication_chain_valuation_height_bounds_5_6) : main_theorem_bundle_valuation_height_bounds_5 :=
  fun hC hF h_intro_59 hA nonvanishing_period hDiv hN ↦ hP hC hF h_intro_59 (hU hA h_intro_59) (hL h_intro_59) nonvanishing_period hDiv hN

end valuation_height_bounds_4
