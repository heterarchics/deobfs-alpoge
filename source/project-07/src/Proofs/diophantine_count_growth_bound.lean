module
public import Proofs.cubic_moment_bounds
public import Proofs.cubic_form_divisibility
public import Proofs.divisor_count_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds

def diophantine_count_bound (K : ℕ → ℕ) : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ (m : ℤ) (T : Finset (Fin 3 → ℤ)),
  (∀ y ∈ T, (∀ i, 3 * |y i| ≤ s) ∧ cubic_form_a_u_v_w s (y 0) (y 1) (y 2) = m ∧
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ s ∧ ∀ i, (p : ℤ) ∣ y i)) →
      (T.card : ℝ) ≤ K n * (s : ℝ) ^ (1 / (n + 1) : ℝ)

def gcd_triple_cardinality : Prop := ∀ K : ℕ → ℕ, diophantine_count_bound K →
  fourth_moment_bound_cubic_moment_bounds fun n => 8 * divisor_bound_exponent_pair_correlation_hypotheses n * K (2 * n + 1)

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
