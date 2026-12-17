import Proofs.approximation_sandwich_bounds

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments

structure growth_param_conditions (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  log_bound_by_c : Real.log J ≤ t
  U36_one_plus_U_bound : 20 ≤ J
  b_lower_bound : 20 ≤ b
  t_lower_bound : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  t_pow_c_le_j : t ^ C ≤ J
  growth_bound_ineq : t ^ (10 * (b + 30)) ≤ J

structure main_construction_data_additive_combinatorics_sieve {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.good_curve_structure c₀
  h_growth_conditions_2 : growth_param_conditions n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n
  good_set_exists : sieve_data_structure_growth_sequence_moments d b C J (sequence_finset (1 / 2) (inv_sq J) (Real.log J ^ b)) ζ
  coproduct_filter_object : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    module_map_teichmuller.approximation_sandwich_bounds.approx_congruence_structure_approximation_sandwich_bounds_3 (inv_sq J) (sequence_finset (1 / 2) (inv_sq J) (Real.log J ^ b)) (nat_ceil_pow b J) (ζ' P) (ζ P)

namespace main_construction_data_additive_combinatorics_sieve
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ}
def t (W : main_construction_data_additive_combinatorics_sieve d n) : ℝ := Real.log W.J
def Λ (W : main_construction_data_additive_combinatorics_sieve d n) : Finset ℝ := sequence_finset (1 / 2) (inv_sq W.J) (Real.log W.J ^ W.b)
end main_construction_data_additive_combinatorics_sieve

def spec_condition_a : ℝ := 10 ^ 30
def tower_one_lower_bound {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (n : ℕ) : Filter (main_construction_data_additive_combinatorics_sieve d n) := Filter.principal {W | spec_condition_a ≤ W.t}

class shift_le_out (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end bounded_height_framework.E
