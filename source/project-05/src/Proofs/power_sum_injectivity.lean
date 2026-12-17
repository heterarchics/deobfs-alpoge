module
public import Proofs.diophantine_approx_bound_6
public import Proofs.abc_conjecture_equivalences

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds MvPolynomial

def no_proper_subsum_zero {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

def bounded_coefficient_property_valuation_height_bounds_5 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → no_proper_subsum_zero a →
    ∀ i, |(a i : ℝ)| ≤ C * (radical_diophantine_approximation_height_bounds (∏ j, a j).natAbs : ℝ) ^ κ

def exists_bounded_coefficient_valuation_height_bounds_5 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ κ C : ℝ, bounded_coefficient_property_valuation_height_bounds_5 n κ C

def power_sum_multiset_injectivity : Prop :=
  ∀ r s : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (x : Fin r → ℕ) (y : Fin s → ℕ),
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → ∑ i, x i ^ N = ∑ j, y j ^ N →
      Finset.univ.val.map x = Finset.univ.val.map y

def injective_polynomial_pair : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun p : ℚ × ℚ => eval ![p.1, p.2] f

def odd_power_sum_injectivity : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → Function.Injective fun p : ℚ × ℚ => p.1 ^ N + 3 * p.2 ^ N

def finite_power_sum_solutions : Prop :=
  ∀ N : ℕ, 13 ≤ N → {v : Fin 4 → ℤ | v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N ∧
    Finset.univ.gcd v = 1 ∧ no_proper_subsum_zero ![v 0 ^ N, v 1 ^ N, -v 2 ^ N, -v 3 ^ N]}.Finite

def finite_nonvanishing_solutions : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : ℝ, 0 < e → ∃ (G : MvPolynomial (Fin n) ℤ) (k : ℕ),
    G.IsHomogeneous k ∧ ¬ (∑ i, X i) ∣ G ∧
    {u : Fin n → ℤ | ∑ i, u i = 0 ∧ Finset.univ.gcd u = 1 ∧ (∀ i, u i ≠ 0) ∧
      (∃ p : Fin n → ℕ, (∀ i, 1 ≤ p i) ∧ ∑ i, (1 : ℝ) / p i ≤ 1 - e ∧
        ∀ i, def_kth_power_free (p i) (u i).natAbs) ∧ eval u G ≠ 0}.Finite

def bounded_coefficient_exponent_below_13_4 : Prop := ∃ κ C : ℝ, κ < 13 / 4 ∧ bounded_coefficient_property_valuation_height_bounds_5 4 κ C

def implies_exists_bounded_coefficient : Prop := uniform_linear_growth_bound → exists_bounded_coefficient_valuation_height_bounds_5

def implies_power_sum_injectivity : Prop := exists_bounded_coefficient_valuation_height_bounds_5 → power_sum_multiset_injectivity

def main_implication_a_valuation_height_bounds_5 : Prop := exists_bounded_coefficient_valuation_height_bounds_5 → injective_polynomial_pair

def main_implication_b_valuation_height_bounds_5 : Prop := bounded_coefficient_exponent_below_13_4 → finite_power_sum_solutions

def main_implication_c_valuation_height_bounds_5 : Prop := diophantine_approximation_bound_diophantine_approximation_height_bounds → finite_nonvanishing_solutions

def monotone_in_kappa : Prop :=
  ∀ (n : ℕ) (κ κ' C : ℝ), κ ≤ κ' → 0 ≤ C → bounded_coefficient_property_valuation_height_bounds_5 n κ C → bounded_coefficient_property_valuation_height_bounds_5 n κ' C

def gcd_power_divisibility : Prop :=
  ∀ (n N : ℕ) (c x : Fin n → ℤ), (∀ i, c i ≠ 0) → Finset.univ.gcd x = 1 →
    Finset.univ.gcd (fun i => c i * x i ^ N) ∣ ∏ i, c i

def height_bound_property_valuation_height_bounds_5_2 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ (c x : Fin n → ℤ) (N : ℕ), (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    Finset.univ.gcd x = 1 → no_proper_subsum_zero (fun i => c i * x i ^ N) →
    ∀ H : ℝ, (∀ j, |(x j : ℝ)| ≤ H) →
      ∀ i, |(x i : ℝ)| ^ N ≤ |((∏ j, c j : ℤ) : ℝ)| * C * (|((∏ j, c j : ℤ) : ℝ)| * H ^ n) ^ κ

def implies_height_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → gcd_power_divisibility → bounded_coefficient_property_valuation_height_bounds_5 n κ C → height_bound_property_valuation_height_bounds_5_2 n κ C

def finiteness_of_solutions_valuation_height_bounds_5 (n : ℕ) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i ≠ 0) → ∀ N : ℕ, (n : ℝ) * κ < N →
    {x : Fin n → ℤ | ∑ i, c i * x i ^ N = 0 ∧ Finset.univ.gcd x = 1 ∧
      no_proper_subsum_zero (fun i => c i * x i ^ N)}.Finite

def implies_finiteness : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → height_bound_property_valuation_height_bounds_5_2 n κ C → finiteness_of_solutions_valuation_height_bounds_5 n κ

def minimal_zero_sum_partition : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∃ B : Finset (Finset (Fin n)), (B : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧ ∀ b ∈ B, b.Nonempty ∧ ∑ i ∈ b, a i = 0 ∧
        ∀ s ⊆ b, s.Nonempty → s ≠ b → ∑ i ∈ s, a i ≠ 0

def unit_sum_zero_implies_n_two : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), 0 < n → (∀ i, a i = 1 ∨ a i = -1) → ∑ i, a i = 0 →
    no_proper_subsum_zero a → n = 2

def main_theorem_a : Prop :=
  implies_height_bound_valuation_height_bounds_5_2 → gcd_power_divisibility → monotone_in_kappa → minimal_zero_sum_partition → unit_sum_zero_implies_n_two →
    implies_power_sum_injectivity

def main_theorem_b_2 : Prop :=
  implies_height_bound_valuation_height_bounds_5_2 → gcd_power_divisibility → monotone_in_kappa → implies_finiteness → main_implication_b_valuation_height_bounds_5

def rational_power_not_three : Prop := ∀ N : ℕ, 2 ≤ N → ∀ q : ℚ, q ^ N ≠ 3 ∧ q ^ N ≠ -3

def main_theorem_c : Prop :=
  implies_height_bound_valuation_height_bounds_5_2 → gcd_power_divisibility → monotone_in_kappa → minimal_zero_sum_partition → rational_power_not_three →
    exists_bounded_coefficient_valuation_height_bounds_5 → odd_power_sum_injectivity

def main_implication_d_valuation_height_bounds_5 : Prop := odd_power_sum_injectivity → injective_polynomial_pair

def root_bound_inequality_valuation_height_bounds_5 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → def_kth_power_free k m → (radical_diophantine_approximation_height_bounds m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k)

def product_submultiplicative : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℤ), radical_diophantine_approximation_height_bounds (∏ i, u i).natAbs ≤ ∏ i, radical_diophantine_approximation_height_bounds (u i).natAbs

def root_bound_product_implication : Prop :=
  root_bound_inequality_valuation_height_bounds_5 → product_submultiplicative → main_implication_c_valuation_height_bounds_5

end valuation_height_bounds_4
