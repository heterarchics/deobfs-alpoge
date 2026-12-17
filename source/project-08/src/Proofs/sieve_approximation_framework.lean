import Proofs.sandwich_approximation_bounds

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

structure growth_param_conditions (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  log2_le_level : Real.log J ≤ t
  U36_one_plus_U_bound : 20 ≤ J
  b_lower_bound : 20 ≤ b
  t_lower_bound : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  t_pow_c_le_j : t ^ C ≤ J
  growth_bound_ineq : t ^ (10 * (b + 30)) ≤ J

structure sieve_data_bundle {A : adelic_structure} (d : entropy_structure A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.good_curve_structure c₀
  h_growth_conditions : growth_param_conditions n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  good_set_exists : good_set_existence d b C J (sequence_finset (1 / 2) (inv_sq J) (Real.log J ^ b)) ζ
  coproduct_filter_object : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    module_map_teichmuller.approximation_sandwich_bounds.approx_congruence_structure_approximation_sandwich_bounds_2 (inv_sq J) (sequence_finset (1 / 2) (inv_sq J) (Real.log J ^ b)) (nat_ceil_pow b J) (ζ' P) (ζ P)

namespace sieve_data_bundle
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ}
def t (W : sieve_data_bundle d n) : ℝ := Real.log W.J
def Λ (W : sieve_data_bundle d n) : Finset ℝ := sequence_finset (1 / 2) (inv_sq W.J) (Real.log W.J ^ W.b)
end sieve_data_bundle

def valuation_subring_integral : ℝ := 10 ^ 30
def sigma_tendsto_at_top {A : adelic_structure} (d : entropy_structure A) (n : ℕ) : Filter (sieve_data_bundle d n) := Filter.principal {W | valuation_subring_integral ≤ W.t}

class bounded_by_m (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end bounded_height_framework.E
