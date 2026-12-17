module
public import Proofs.factorial_log_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

open scoped Nat

def log_inequalities_2 : Prop :=
  radical_upper_bound_by_four_to_omega → stirling_inequality_squarefree_gap_density_3 → ∀ K₀ : ℕ, factorial_plus_b_bound 1 K₀ →
    log_factorial_bound_property (bound_K0_B K₀)

def prop_one_param_construction : Prop :=
  radical_upper_bound_by_four_to_omega → ∀ K₀ : ℕ, power_plus_b_bound 1 K₀ →
    power_factorial_bound_property (bound_K0_a_B K₀)

def product_sum_inequality : Prop :=
  ∀ (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ),
    y ^ 2 * |∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      (∏ d ∈ D, (1 + |t d|)) * |y| ^ D.card

def power_inequality_2ab_2 : Prop :=
  ∀ A B n : ℕ, 1 ≤ A → 1 ≤ B → 4 * A * B ^ 2 ≤ n → A * B ^ n < n !

def prop_K_convergence : Prop :=
  factorial_perfect_power_bound → product_sum_inequality → power_inequality_2ab_2 → ∀ K : ℕ → ℕ,
    (∀ k : ℕ, 2 ≤ k → power_plus_factorial_bound (1 / (((k - 1 : ℕ) : ℝ) + 1)) (K (k - 1))) →
      shifted_product_factorial_bound K

def prop_K_implies_transform : Prop :=
  ∀ K : ℕ → ℕ, shifted_product_factorial_bound K → factorial_factor_gap_property (sum_bound_K_m K)

def prop_primrec_computability : Prop :=
  Primrec₂ bound_K0_B ∧
    Primrec (fun p : ℕ × ℕ × ℕ => bound_K0_a_B p.1 p.2.1 p.2.2)

def primrec_composite_bound : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => composite_bound_m_k p.1 p.2.1 p.2.2) ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (sum_bound_K_m K)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
