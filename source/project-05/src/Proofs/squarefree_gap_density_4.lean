module
public import Proofs.squarefree_number_gaps
public import Proofs.radical_abc_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

def sparse_consecutive_pairs_subpolynomial : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ def_squarefree n ∧ def_squarefree (n + 1)}.ncard : ℝ) ≤ C * (x : ℝ) ^ ε

def finite_triple_gap_set : Prop := {n : ℕ | def_kth_power_free 3 n ∧ def_kth_power_free 3 (n + 2)}.Finite

def parity_decomposition_and_high_multiplicity : Prop := ∀ n : ℕ, def_squarefree n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3

def pell_solution_identities : Prop :=
  ∀ a b c d a' c' : ℕ, 0 < a → 0 < b → 0 < d → d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 →
    d ^ 3 * c' ^ 2 = b ^ 3 * a' ^ 2 + 1 → a < a' → 2 * a ≤ a'

def logarithmic_count_of_solutions : Prop :=
  ∀ b d X : ℕ, 0 < b → 0 < d →
    {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1}.ncard ≤
      Nat.log 2 X + 1

def gap_implies_log_count : Prop := pell_solution_identities → logarithmic_count_of_solutions

def radical_properties : Prop :=
  ∀ ε K : ℝ, 0 < ε → abc_inequality ε K → ∀ n a b c d : ℕ, 0 < n → n = a ^ 2 * b ^ 3 →
    n + 1 = c ^ 2 * d ^ 3 → ((b * d : ℕ) : ℝ) ^ ((1 + ε) / 2) ≤ K * ((n + 1 : ℕ) : ℝ) ^ ε

def power_free_decomposition_bounds : Prop :=
  parity_decomposition_and_high_multiplicity → logarithmic_count_of_solutions → radical_properties → abc_conjecture → sparse_consecutive_pairs_subpolynomial

def epsilon_ten_implies_finite_triple_gap : Prop := (∃ K, generalized_abc_linear (1 / 10) K) → finite_triple_gap_set

end bounded_height_framework.squarefree_gap_density
