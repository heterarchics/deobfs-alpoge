import Proofs.admissible_approximation_framework
import Proofs.iterated_power_growth_bound
import Proofs.diophantine_expression
import Proofs.schanuel_sieving_mono
import Proofs.valuation_approximation_framework
import Proofs.polynomial_vanishing_bounds
import Proofs.cardinality_power_relation

namespace bounded_height_framework.eventually_rat_approximation_pow4
open E height_bound_monomial_system E.hydra_growth_complexity_bounds weighted_degree_support
open tower_data_probabilistic_independence_bounds (power_relation_preservation)

theorem monotone_in_y_growth_bounds_diophantine {y c y' a : ℕ} (h : equiv_structure 0 y c a) (le : y + c ≤ y') : equiv_structure 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem from_power_bound {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : equiv_structure 0 y 0 a :=
  tower_bound_of_single_exp (h.trans (Nat.pow_le_pow_right two_pos le))

theorem growth_bound_growth_bounds_diophantine {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : equiv_structure 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : equiv_structure 0 y 0 K) :
        equiv_structure 0 (y + 3 * i + 100) 0 (pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a K) := by
  have n := @tower_bound_large_y 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : equiv_structure 0 y 0 (a ^ 2) := from_power_bound ha hi
  have A : equiv_structure 0 y 0 a := b.weight_dominate (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := power_relation_preservation
    (((power_relation_preservation (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (power_relation_preservation E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, equiv_structure 0 y c z → c ≤ 30 → equiv_structure 0 (y + 2 * i + 30) 0 z :=
      fun h hc => monotone_in_y_growth_bounds_diophantine h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (monotone_in_y_growth_bounds_diophantine H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := power_relation_preservation Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact monotone_in_y_growth_bounds_diophantine ((((monotone_in_y_growth_bounds_diophantine X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (monotone_in_y_growth_bounds_diophantine Z (by omega))).add
    (monotone_in_y_growth_bounds_diophantine (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end bounded_height_framework.eventually_rat_approximation_pow4
